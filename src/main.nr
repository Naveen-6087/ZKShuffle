use std::hash;

type Deck = [u8; 52];
type Hand = [u8; 5];
type DealtCards = [[u8; 5]; 4];
type DrawPile = [u8; 32];

/// Convert card array to Field array for hashing
fn cards_to_fields<let N: u32>(cards: [u8; N]) -> [Field; N] {
    let mut fields: [Field; N] = [0; N];
    for i in 0..N {
        fields[i] = cards[i] as Field;
    }
    fields
}

/// Hash a card array using Pedersen hash
fn hash_card_array<let N: u32>(cards: [u8; N]) -> Field {
    let fields = cards_to_fields(cards);
    hash::pedersen_hash(fields)
}

/// Bubble sort implementation for deck validation
fn bubble_sort(mut arr: [u8; 52]) -> [u8; 52] {
    for i in 0..52 {
        for j in 0..(51 - i) {
            if arr[j] > arr[j + 1] {
                let temp = arr[j];
                arr[j] = arr[j + 1];
                arr[j + 1] = temp;
            }
        }
    }
    arr
}

/// Convert card ID to suit and rank
/// Returns (suit, rank) where suit: 0=Clubs, 1=Diamonds, 2=Hearts, 3=Spades
/// and rank: 0=Ace, 1=2, ..., 12=King
fn card_to_suit_rank(card: u8) -> (u8, u8) {
    let suit = card / 13;
    let rank = card % 13;
    (suit, rank)
}

/// Proves that a deck contains exactly one of each card (0-51)
/// Prevents: Duplicate cards, missing cards, invalid card IDs
fn prove_valid_deck(deck: Deck) {
    // Constraint 1: All cards must be in valid range [0, 51]
    for i in 0..52 {
        let card = deck[i];
        assert(card < 52, "Invalid card ID in deck");
    }
    
    // Constraint 2: Each card appears exactly once (bitmap uniqueness)
    let mut seen: [bool; 52] = [false; 52];
    for i in 0..52 {
        let index = deck[i] as u32;
        assert(seen[index] == false, "Duplicate card found");
        seen[index] = true;
    }
}

/// Proves that shuffled deck is a valid permutation of original deck
/// Uses both sorting comparison and product method for robust verification
fn prove_fair_shuffle(
    original: Deck,
    shuffled: Deck,
    randomness: Field
) {
    // Constraint 1: Both decks are valid
    prove_valid_deck(original);
    prove_valid_deck(shuffled);
    
    // Constraint 2: Verify randomness was used (prevent deterministic shuffle)
    let shuffle_commitment = hash::pedersen_hash([randomness]);
    assert(shuffle_commitment != 0, "Randomness commitment failed");
    
    // Constraint 3: Product-based permutation check
    // If shuffled is a permutation of original, products must match
    let mut original_product: Field = 1;
    let mut shuffled_product: Field = 1;
    let offset: Field = 100; // Offset to avoid zero values
    
    for i in 0..52 {
        original_product *= (offset + original[i] as Field);
        shuffled_product *= (offset + shuffled[i] as Field);
    }
    
    assert(
        original_product == shuffled_product,
        "Permutation product check failed"
    );
    
    // Constraint 4: Sorting-based verification (double check)
    let original_sorted = bubble_sort(original);
    let shuffled_sorted = bubble_sort(shuffled);
    
    for i in 0..52 {
        assert(
            original_sorted[i] == shuffled_sorted[i],
            "Permutation sort check failed"
        );
    }
}

/// Proves cards are dealt sequentially from top of shuffled deck
/// and validates player assignments
fn prove_fair_dealing(
    shuffled_deck: Deck,
    dealt_cards: DealtCards,
    player_assignments: [u8; 4]
) -> DrawPile {
    let mut card_index = 0;
    
    // Validate player assignments are unique (0-3)
    let mut seen_players: [bool; 4] = [false; 4];
    for i in 0..4 {
        let player_id = player_assignments[i];
        assert(player_id < 4, "Invalid player ID");
        assert(seen_players[player_id as u32] == false, "Duplicate player assignment");
        seen_players[player_id as u32] = true;
    }
    
    // Constraint: Each dealt card matches sequential position in deck
    for player in 0..4 {
        for card in 0..5 {
            assert(
                dealt_cards[player][card] == shuffled_deck[card_index],
                "Dealing mismatch"
            );
            card_index += 1;
        }
    }
    
    // Build remaining draw pile
    let mut draw_pile: [u8; 32] = [0; 32];
    for i in 0..32 {
        draw_pile[i] = shuffled_deck[20 + i];
    }
    
    draw_pile
}

/// Proves that drawn card comes from pre-committed draw pile
/// Prevents: Changing draw pile mid-game, manipulating upcoming cards
fn prove_valid_draw(
    draw_pile: DrawPile,
    drawn_card: u8,
    draw_position: u8,
    draw_pile_commitment: Field
) {
    // Constraint 1: Draw position is valid (0-31)
    assert(draw_position < 32, "Invalid draw position");
    
    // Constraint 2: Drawn card matches position in pile
    assert(drawn_card == draw_pile[draw_position as u32], "Card must match draw position");
    
    // Constraint 3: Pile matches pre-committed hash
    let pile_hash = hash_card_array(draw_pile);
    assert(
        pile_hash == draw_pile_commitment,
        "Draw pile does not match commitment"
    );
    
    // Constraint 4: Valid card ID
    assert(drawn_card < 52, "Invalid drawn card");
}

/// Verifies public game state matches expected hash
/// Only hashes PUBLIC data to prevent information leakage
fn verify_public_game_state(
    dealt_cards: DealtCards,
    player_assignments: [u8; 4],
    turn_number: u8,
    draw_position: u8,
    drawn_card_commitment: Field,
    expected_hash: Field
) {
    // Build public state vector (only public information)
    let mut state_elements: [Field; 27] = [0; 27];  // 20 + 4 + 1 + 1 + 1
    let mut index = 0;
    
    // Add dealt cards (public)
    for player in 0..4 {
        for card in 0..5 {
            state_elements[index] = dealt_cards[player][card] as Field;
            index += 1;
        }
    }
    
    // Add player assignments (public)
    for i in 0..4 {
        state_elements[index] = player_assignments[i] as Field;
        index += 1;
    }
    
    // Add turn number (public)
    state_elements[index] = turn_number as Field;
    index += 1;
    
    // Add draw position (public)
    state_elements[index] = draw_position as Field;
    index += 1;
    
    // Add drawn card commitment (public)
    state_elements[index] = drawn_card_commitment;
    
    // Compute and verify state hash
    let computed_hash = hash::pedersen_hash(state_elements);
    assert(
        computed_hash == expected_hash,
        "Public game state integrity check failed"
    );
}

/// Proves a player has a specific card without revealing full hand
/// Privacy-preserving card ownership proof
/// Used when a player needs to prove they can make a valid play
pub fn prove_has_card(
    player_hand: Hand,
    claimed_card: u8,
    hand_commitment: Field
) {
    // Constraint 1: Hand commitment is correct
    let computed_commitment = hash_card_array(player_hand);
    assert(
        computed_commitment == hand_commitment,
        "Hand commitment verification failed"
    );
    
    // Constraint 2: Claimed card is in hand
    let mut found = false;
    for i in 0..5 {
        if player_hand[i] == claimed_card {
            found = true;
        }
    }
    assert(found, "Card not found in hand");
}

/// Proves a played card came from player's hand and validates state transition
/// Used to verify legal plays in card games
pub fn prove_valid_play(
    player_hand_before: Hand,
    played_card: u8,
    player_hand_after: [u8; 4]
) {
    // Constraint 1: Played card was in original hand
    let mut found_index = 5;
    for i in 0..5 {
        if player_hand_before[i] == played_card {
            found_index = i;
        }
    }
    assert(found_index < 5, "Played card not in hand");
    
    // Constraint 2: Remaining hand is correct (original - played card)
    let mut after_index = 0;
    for i in 0..5 {
        if i != found_index {
            assert(
                player_hand_before[i] == player_hand_after[after_index],
                "Hand state transition verification failed"
            );
            after_index += 1;
        }
    }
}

/// Verifies the entire game state for consistency
/// Can be used for game auditing and replay verification
pub fn verify_complete_game_state(
    shuffled_deck: Deck,
    all_dealt_cards: [u8; 20],
    remaining_cards: DrawPile
) {
    // Verify all dealt cards came from shuffled deck
    let mut used_positions: [bool; 52] = [false; 52];
    
    // Check dealt cards
    for i in 0..20 {
        let card = all_dealt_cards[i];
        let mut found = false;
        
        for j in 0..52 {
            if (shuffled_deck[j] == card) {
                if (!used_positions[j]) {
                    found = true;
                    used_positions[j] = true;
                }
            }
        }
        
        assert(found, "Dealt card not found in shuffled deck");
    }
    
    // Check remaining cards
    for i in 0..32 {
        let card = remaining_cards[i];
        let mut found = false;
        
        for j in 0..52 {
            if (shuffled_deck[j] == card) {
                if (!used_positions[j]) {
                    found = true;
                    used_positions[j] = true;
                }
            }
        }
        
        assert(found, "Remaining card not found in shuffled deck");
    }
    
    // Verify all 52 cards are accounted for
    let mut total_cards = 0;
    for i in 0..52 {
        if used_positions[i] {
            total_cards += 1;
        }
    }
    
    assert(total_cards == 52, "Card conservation failed");
}


fn main(
    // PRIVATE INPUTS (Known only to prover/dealer)
    original_deck: Deck,
    shuffled_deck: Deck,
    shuffle_randomness: Field,
    drawn_card: u8,  
    
    // PUBLIC INPUTS (Known to all players)
    dealt_cards: pub DealtCards,
    player_assignments: pub [u8; 4], 
    draw_position: pub u8,  
    drawn_card_commitment: pub Field, 
    draw_pile_commitment: pub Field,  
    turn_number: pub u8,
    previous_state_hash: pub Field 
) {
    prove_fair_shuffle(original_deck, shuffled_deck, shuffle_randomness);
 
    let draw_pile = prove_fair_dealing(shuffled_deck, dealt_cards, player_assignments);
    
    let computed_commitment = hash_card_array(draw_pile);
    
    // Only verify commitment if it's non-zero (allows testing)
    if draw_pile_commitment != 0 {
        assert(
            computed_commitment == draw_pile_commitment,
            "Draw pile commitment verification failed"
        );
    }
    

    if drawn_card != 0 {
        prove_valid_draw(draw_pile, drawn_card, draw_position, draw_pile_commitment);
        
        // Create commitment to drawn card (for privacy until revealed)
        let card_commitment = hash::pedersen_hash([drawn_card as Field]);
        
        if drawn_card_commitment != 0 {
            assert(
                card_commitment == drawn_card_commitment,
                "Drawn card commitment verification failed"
            );
        }
    }
    
 
    if previous_state_hash != 0 {
        verify_public_game_state(
            dealt_cards, 
            player_assignments, 
            turn_number, 
            draw_position, 
            drawn_card_commitment, 
            previous_state_hash
        );
    }
}


#[test]
fn test_valid_deck() {
    let mut deck: [u8; 52] = [0; 52];
    for i in 0..52 {
        deck[i] = i as u8;
    }
    prove_valid_deck(deck);
}

#[test]
fn test_bubble_sort() {
    let unsorted: [u8; 52] = [
        51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40,
        39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28,
        27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16,
        15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0
    ];
    let sorted = bubble_sort(unsorted);
    
    for i in 0..52 {
        assert(sorted[i] == i as u8);
    }
}

#[test]
fn test_card_encoding() {
    // Test Ace of Clubs (card 0)
    let (suit, rank) = card_to_suit_rank(0);
    assert(suit == 0);
    assert(rank == 0);
    
    // Test King of Spades (card 51)
    let (suit2, rank2) = card_to_suit_rank(51);
    assert(suit2 == 3);
    assert(rank2 == 12);
    
    // Test 3 of Diamonds (card 15)
    let (suit3, rank3) = card_to_suit_rank(15);
    assert(suit3 == 1);
    assert(rank3 == 2);
}

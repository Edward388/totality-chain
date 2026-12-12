/-
  ym/AnimalDec — T27, cycle 41 (area law, lattice-animal count, step 2): decoding.
    bitsOf P m c e s        the bits the recording sweep writes (one per first examination: the mask bit)
    dsweep P bits c e s     the same sweep, reading the bits instead of the mask
    dec_ok                  dsweep P (bitsOf P m c e s ++ rest) c e s = (c', e', s', rest), (c', e', s') those of rsweep
  So the swept selection is a function of the bit string alone.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AnimalRec

namespace AnimalDec

open YMChain GKS S2cComp AnimalRec

def bitsOf : List (List Nat) → List Bool → List Bool → List Bool → List Nat → List Bool
  | [], _, _, _, _ => []
  | _ :: _, [], _, _, _ => []
  | _ :: _, _ :: _, [], _, _ => []
  | _ :: _, _ :: _, _ :: _, [], _ => []
  | q :: P, b :: m, _ :: c, y :: e, s =>
    if (!y && touch q s) = true then b :: (if b = true then bitsOf P m c e (zadd s q) else bitsOf P m c e s)
    else bitsOf P m c e s

def dsweep : List (List Nat) → List Bool → List Bool → List Bool → List Nat → List Bool × List Bool × List Nat × List Bool
  | [], bits, c, e, s => (c, e, s, bits)
  | _ :: _, bits, [], e, s => ([], e, s, bits)
  | _ :: _, bits, _ :: _, [], s => ([], [], s, bits)
  | q :: P, bits, x :: c, y :: e, s =>
    if (!y && touch q s) = true then
      if bits.headD false = true then ((true :: (dsweep P bits.tail c e (zadd s q)).1), (true :: (dsweep P bits.tail c e (zadd s q)).2.1), (dsweep P bits.tail c e (zadd s q)).2.2.1, (dsweep P bits.tail c e (zadd s q)).2.2.2) else ((x :: (dsweep P bits.tail c e s).1), (true :: (dsweep P bits.tail c e s).2.1), (dsweep P bits.tail c e s).2.2.1, (dsweep P bits.tail c e s).2.2.2)
    else ((x :: (dsweep P bits c e s).1), (y :: (dsweep P bits c e s).2.1), (dsweep P bits c e s).2.2.1, (dsweep P bits c e s).2.2.2)

theorem ds_unf (q : List Nat) (P : List (List Nat)) (bits : List Bool) (x y : Bool) (c e : List Bool) (s : List Nat) :
    dsweep (q :: P) bits (x :: c) (y :: e) s =
      if (!y && touch q s) = true then (if bits.headD false = true then ((true :: (dsweep P bits.tail c e (zadd s q)).1), (true :: (dsweep P bits.tail c e (zadd s q)).2.1), (dsweep P bits.tail c e (zadd s q)).2.2.1, (dsweep P bits.tail c e (zadd s q)).2.2.2) else ((x :: (dsweep P bits.tail c e s).1), (true :: (dsweep P bits.tail c e s).2.1), (dsweep P bits.tail c e s).2.2.1, (dsweep P bits.tail c e s).2.2.2)) else ((x :: (dsweep P bits c e s).1), (y :: (dsweep P bits c e s).2.1), (dsweep P bits c e s).2.2.1, (dsweep P bits c e s).2.2.2) := rfl

theorem bits_add (q : List Nat) (P : List (List Nat)) (b x y : Bool) (m c e : List Bool) (s : List Nat)
    (ht : (!y && touch q s) = true) (hb : b = true) : bitsOf (q :: P) (b :: m) (x :: c) (y :: e) s = true :: bitsOf P m c e (zadd s q) := by
  show (if (!y && touch q s) = true then b :: (if b = true then bitsOf P m c e (zadd s q) else bitsOf P m c e s)
    else bitsOf P m c e s) = _
  rw [FiniteRecChain.ite_pos' _ _ ht, FiniteRecChain.ite_pos' _ _ hb, hb]

theorem bits_rej (q : List Nat) (P : List (List Nat)) (b x y : Bool) (m c e : List Bool) (s : List Nat)
    (ht : (!y && touch q s) = true) (hb : ¬ b = true) : bitsOf (q :: P) (b :: m) (x :: c) (y :: e) s = false :: bitsOf P m c e s := by
  show (if (!y && touch q s) = true then b :: (if b = true then bitsOf P m c e (zadd s q) else bitsOf P m c e s)
    else bitsOf P m c e s) = _
  rw [FiniteRecChain.ite_pos' _ _ ht, FiniteRecChain.ite_neg' _ _ hb]
  cases b with
  | false => rfl
  | true => exact absurd rfl hb

theorem bits_skip (q : List Nat) (P : List (List Nat)) (b x y : Bool) (m c e : List Bool) (s : List Nat)
    (ht : ¬ (!y && touch q s) = true) : bitsOf (q :: P) (b :: m) (x :: c) (y :: e) s = bitsOf P m c e s := by
  show (if (!y && touch q s) = true then b :: (if b = true then bitsOf P m c e (zadd s q) else bitsOf P m c e s)
    else bitsOf P m c e s) = _
  rw [FiniteRecChain.ite_neg' _ _ ht]

/-- **Decoding the bit string reproduces the recording sweep.** -/
theorem dec_ok : ∀ (P : List (List Nat)) (m c e : List Bool) (s : List Nat) (out rest : List Bool),
    P.length = m.length → m.length = c.length → c.length = e.length →
    dsweep P (bitsOf P m c e s ++ rest) c e s =
      ((rsweep P m c e s out).1, (rsweep P m c e s out).2.1, (rsweep P m c e s out).2.2.1, rest)
  | [], [], [], [], _, _, _, _, _, _ => rfl
  | q :: P, b :: m, x :: c, y :: e, s, out, rest, h1, h2, h3 => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    have h3' : c.length = e.length := Nat.succ.inj h3
    by_cases ht : (!y && touch q s) = true
    · by_cases hb : b = true
      · rw [bits_add q P b x y m c e s ht hb, show (true :: bitsOf P m c e (zadd s q)) ++ rest = true :: (bitsOf P m c e (zadd s q) ++ rest) from rfl, rs_add q P b x y m c e s out ht hb, ds_unf, FiniteRecChain.ite_pos' _ _ ht,
          FiniteRecChain.ite_pos' _ _ (show (true :: (bitsOf P m c e (zadd s q) ++ rest)).headD false = true from rfl)]
        rw [show (true :: (bitsOf P m c e (zadd s q) ++ rest)).tail = bitsOf P m c e (zadd s q) ++ rest from rfl, dec_ok P m c e (zadd s q) (out ++ [true]) rest h1' h2' h3']
      · rw [bits_rej q P b x y m c e s ht hb, show (false :: bitsOf P m c e s) ++ rest = false :: (bitsOf P m c e s ++ rest) from rfl, rs_rej q P b x y m c e s out ht hb, ds_unf, FiniteRecChain.ite_pos' _ _ ht,
          FiniteRecChain.ite_neg' _ _ (show ¬ (false :: (bitsOf P m c e s ++ rest)).headD false = true from fun e => Bool.noConfusion e)]
        rw [show (false :: (bitsOf P m c e s ++ rest)).tail = bitsOf P m c e s ++ rest from rfl, dec_ok P m c e s (out ++ [false]) rest h1' h2' h3']
    · rw [bits_skip q P b x y m c e s ht, rs_skip q P b x y m c e s out ht, ds_unf, FiniteRecChain.ite_neg' _ _ ht,
        dec_ok P m c e s out rest h1' h2' h3']

end AnimalDec

#print axioms AnimalDec.bitsOf
#print axioms AnimalDec.dsweep
#print axioms AnimalDec.ds_unf
#print axioms AnimalDec.bits_add
#print axioms AnimalDec.bits_rej
#print axioms AnimalDec.bits_skip
#print axioms AnimalDec.dec_ok

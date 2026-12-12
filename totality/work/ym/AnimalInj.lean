/-
  ym/AnimalInj — T27, cycle 42 (area law, lattice-animal count, step 3): connected masks are determined by their bit code.
    rs_inv, rs_len2   the recording sweep keeps the consistency invariant and the length of the examined mask
    riter             |P| recording sweeps from (∅, ∅, loop); riter_ok: it follows S2cIter.iter
    bitsIt / code     the concatenated bits of the sweeps
    diter, dec_iter   iterated decoding reproduces riter from the code alone
    code_inj          two connected masks (comp C = C) with the same code are equal
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AnimalDec

namespace AnimalInj

open YMChain GKS S2cComp S2cIter AnimalRec AnimalDec

theorem app_assoc {A : Type} : ∀ (a b c : List A), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc a b c)

theorem app_nil {A : Type} : ∀ (a : List A), a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (List.cons x) (app_nil a)

theorem inv_falses : ∀ m : List Bool, Inv m (falses m.length) (falses m.length)
  | [] => trivial
  | _ :: m => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, inv_falses m⟩

theorem rs_inv : ∀ (P : List (List Nat)) (m c e : List Bool) (s : List Nat) (out : List Bool),
    P.length = m.length → m.length = c.length → c.length = e.length → Inv m c e →
    Inv m (rsweep P m c e s out).1 (rsweep P m c e s out).2.1
  | [], [], [], [], _, _, _, _, _, _ => trivial
  | q :: P, b :: m, x :: c, y :: e, s, out, h1, h2, h3, hI => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    have h3' : c.length = e.length := Nat.succ.inj h3
    by_cases ht : (!y && touch q s) = true
    · by_cases hb : b = true
      · rw [rs_add q P b x y m c e s out ht hb]
        exact ⟨fun _ => rfl, fun _ h => Bool.noConfusion h, rs_inv P m c e (zadd s q) (out ++ [true]) h1' h2' h3' hI.2.2⟩
      · rw [rs_rej q P b x y m c e s out ht hb]
        have hbf : b = false := by
          cases b with
          | false => rfl
          | true => exact absurd rfl hb
        exact ⟨fun _ => rfl, fun _ _ => hbf, rs_inv P m c e s (out ++ [false]) h1' h2' h3' hI.2.2⟩
    · rw [rs_skip q P b x y m c e s out ht]
      exact ⟨hI.1, hI.2.1, rs_inv P m c e s out h1' h2' h3' hI.2.2⟩

theorem rs_len2 : ∀ (P : List (List Nat)) (m c e : List Bool) (s : List Nat) (out : List Bool),
    P.length = m.length → m.length = c.length → c.length = e.length → (rsweep P m c e s out).2.1.length = e.length
  | [], [], [], [], _, _, _, _, _ => rfl
  | q :: P, b :: m, x :: c, y :: e, s, out, h1, h2, h3 => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    have h3' : c.length = e.length := Nat.succ.inj h3
    by_cases ht : (!y && touch q s) = true
    · by_cases hb : b = true
      · rw [rs_add q P b x y m c e s out ht hb]
        exact congrArg Nat.succ (rs_len2 P m c e (zadd s q) (out ++ [true]) h1' h2' h3')
      · rw [rs_rej q P b x y m c e s out ht hb]
        exact congrArg Nat.succ (rs_len2 P m c e s (out ++ [false]) h1' h2' h3')
    · rw [rs_skip q P b x y m c e s out ht]
      exact congrArg Nat.succ (rs_len2 P m c e s out h1' h2' h3')

def riter (P : List (List Nat)) (m : List Bool) (n : List Nat) : Nat → List Bool × List Bool × List Nat
  | 0 => (falses P.length, falses P.length, n)
  | k + 1 => ((rsweep P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2 []).1,
      (rsweep P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2 []).2.1,
      (rsweep P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2 []).2.2.1)

theorem riter_ok (P : List (List Nat)) (m : List Bool) (n : List Nat) (hm : P.length = m.length) : ∀ k,
    (riter P m n k).1 = (iter P m n k).1 ∧ (riter P m n k).2.2 = (iter P m n k).2 ∧
    (riter P m n k).2.1.length = P.length ∧ Inv m (riter P m n k).1 (riter P m n k).2.1
  | 0 => ⟨rfl, rfl, len_falses _, by show Inv m (falses P.length) (falses P.length); rw [hm]; exact inv_falses m⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := riter_ok P m n hm k
    have hc : (riter P m n k).1.length = P.length := by rw [h1]; exact iter_len P m n hm k
    have L2 : m.length = (riter P m n k).1.length := by rw [hc, hm]
    have L3 : (riter P m n k).1.length = (riter P m n k).2.1.length := by rw [hc, h3]
    have A := rsweep_agree P m _ _ (riter P m n k).2.2 [] hm L2 L3 h4
    refine ⟨?_, ?_, ?_, rs_inv P m _ _ _ [] hm L2 L3 h4⟩
    · show (rsweep P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2 []).1 = (sweep P m (iter P m n k).1 (iter P m n k).2).1
      rw [A.1, h1, h2]
    · show (rsweep P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2 []).2.2.1 = (sweep P m (iter P m n k).1 (iter P m n k).2).2
      rw [A.2, h1, h2]
    · show (rsweep P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2 []).2.1.length = P.length
      rw [rs_len2 P m _ _ _ [] hm L2 L3, h3]

def bitsIt (P : List (List Nat)) (m : List Bool) (n : List Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => bitsIt P m n k ++ bitsOf P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2

def diter (P : List (List Nat)) (bits : List Bool) (n : List Nat) : Nat → List Bool × List Bool × List Nat × List Bool
  | 0 => (falses P.length, falses P.length, n, bits)
  | k + 1 => dsweep P (diter P bits n k).2.2.2 (diter P bits n k).1 (diter P bits n k).2.1 (diter P bits n k).2.2.1

theorem dec_iter (P : List (List Nat)) (m : List Bool) (n : List Nat) (hm : P.length = m.length) : ∀ (k : Nat) (rest : List Bool),
    diter P (bitsIt P m n k ++ rest) n k = ((riter P m n k).1, (riter P m n k).2.1, (riter P m n k).2.2, rest)
  | 0, _ => rfl
  | k + 1, rest => by
    obtain ⟨h1, _, h3, _⟩ := riter_ok P m n hm k
    have hc : (riter P m n k).1.length = P.length := by rw [h1]; exact iter_len P m n hm k
    have L2 : m.length = (riter P m n k).1.length := by rw [hc, hm]
    have L3 : (riter P m n k).1.length = (riter P m n k).2.1.length := by rw [hc, h3]
    show dsweep P (diter P ((bitsIt P m n k ++ bitsOf P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2) ++ rest) n k).2.2.2
      (diter P ((bitsIt P m n k ++ bitsOf P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2) ++ rest) n k).1
      (diter P ((bitsIt P m n k ++ bitsOf P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2) ++ rest) n k).2.1
      (diter P ((bitsIt P m n k ++ bitsOf P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2) ++ rest) n k).2.2.1 = _
    rw [app_assoc, dec_iter P m n hm k]
    exact dec_ok P m _ _ _ [] rest hm L2 L3

def code (P : List (List Nat)) (m : List Bool) (n : List Nat) : List Bool := bitsIt P m n P.length

/-- **A connected mask (comp C = C) is determined by its bit code.** -/
theorem code_inj (P : List (List Nat)) (n : List Nat) (m m' : List Bool) (hm : P.length = m.length) (hm' : P.length = m'.length)
    (hc : (iter P m n P.length).1 = m) (hc' : (iter P m' n P.length).1 = m') (e : code P m n = code P m' n) : m = m' := by
  have d := dec_iter P m n hm P.length []
  have d' := dec_iter P m' n hm' P.length []
  rw [app_nil] at d d'
  have f : (riter P m n P.length).1 = (riter P m' n P.length).1 := by
    have g := congrArg (fun y : List Bool × List Bool × List Nat × List Bool => y.1) d
    have g' := congrArg (fun y : List Bool × List Bool × List Nat × List Bool => y.1) d'
    have ee : code P m n = bitsIt P m n P.length := rfl
    have ee' : code P m' n = bitsIt P m' n P.length := rfl
    rw [← ee] at g; rw [← ee', ← e] at g'
    exact g.symm.trans g'
  rw [(riter_ok P m n hm P.length).1, (riter_ok P m' n hm' P.length).1, hc, hc'] at f
  exact f

end AnimalInj

#print axioms AnimalInj.app_assoc
#print axioms AnimalInj.app_nil
#print axioms AnimalInj.inv_falses
#print axioms AnimalInj.rs_inv
#print axioms AnimalInj.rs_len2
#print axioms AnimalInj.riter
#print axioms AnimalInj.riter_ok
#print axioms AnimalInj.bitsIt
#print axioms AnimalInj.diter
#print axioms AnimalInj.dec_iter
#print axioms AnimalInj.code
#print axioms AnimalInj.code_inj

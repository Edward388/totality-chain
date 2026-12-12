/-
  ym/AnimalLen — T27, cycle 43 (area law, lattice-animal count, step 4): the code length is the number of examined plaquettes.
    bits_len    |bitsOf P m c e s| + #e = #(examined mask after the sweep)
    code_len    |code P m n| = #(examined mask after |P| sweeps)
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.AnimalInj

namespace AnimalLen

open YMChain GKS S2cComp S2cIter AnimalRec AnimalDec AnimalInj

theorem bits_len : ∀ (P : List (List Nat)) (m c e : List Bool) (s : List Nat) (out : List Bool),
    P.length = m.length → m.length = c.length → c.length = e.length →
    (bitsOf P m c e s).length + cnt e = cnt (rsweep P m c e s out).2.1
  | [], [], [], [], _, _, _, _, _ => Nat.zero_add _
  | q :: P, b :: m, x :: c, y :: e, s, out, h1, h2, h3 => by
    have h1' : P.length = m.length := Nat.succ.inj h1
    have h2' : m.length = c.length := Nat.succ.inj h2
    have h3' : c.length = e.length := Nat.succ.inj h3
    by_cases ht : (!y && touch q s) = true
    · have hy : y = false := by
        cases y with
        | false => rfl
        | true => exact absurd ht (fun e => Bool.noConfusion e)
      by_cases hb : b = true
      · rw [bits_add q P b x y m c e s ht hb, rs_add q P b x y m c e s out ht hb, hy]
        have ih := bits_len P m c e (zadd s q) (out ++ [true]) h1' h2' h3'
        show ((bitsOf P m c e (zadd s q)).length + 1) + (0 + cnt e) = 1 + cnt (rsweep P m c e (zadd s q) (out ++ [true])).2.1
        rw [← ih]; lib_nat
      · rw [bits_rej q P b x y m c e s ht hb, rs_rej q P b x y m c e s out ht hb, hy]
        have ih := bits_len P m c e s (out ++ [false]) h1' h2' h3'
        show ((bitsOf P m c e s).length + 1) + (0 + cnt e) = 1 + cnt (rsweep P m c e s (out ++ [false])).2.1
        rw [← ih]; lib_nat
    · rw [bits_skip q P b x y m c e s ht, rs_skip q P b x y m c e s out ht]
      have ih := bits_len P m c e s out h1' h2' h3'
      show (bitsOf P m c e s).length + ((if y = true then 1 else 0) + cnt e) = (if y = true then 1 else 0) + cnt (rsweep P m c e s out).2.1
      rw [← ih]
      generalize (if y = true then 1 else 0) = z
      lib_nat

theorem len_app {A : Type} : ∀ (a b : List A), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [len_app a b]; lib_nat

theorem cnt_falses : ∀ k, cnt (falses k) = 0
  | 0 => rfl
  | k + 1 => by show 0 + cnt (falses k) = 0; rw [cnt_falses k]

theorem bitsIt_len (P : List (List Nat)) (m : List Bool) (n : List Nat) (hm : P.length = m.length) :
    ∀ k, (bitsIt P m n k).length = cnt (riter P m n k).2.1
  | 0 => (cnt_falses _).symm
  | k + 1 => by
    obtain ⟨h1, _, h3, _⟩ := riter_ok P m n hm k
    have hc : (riter P m n k).1.length = P.length := by rw [h1]; exact iter_len P m n hm k
    have L2 : m.length = (riter P m n k).1.length := by rw [hc, hm]
    have L3 : (riter P m n k).1.length = (riter P m n k).2.1.length := by rw [hc, h3]
    show (bitsIt P m n k ++ bitsOf P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2).length =
      cnt (rsweep P m (riter P m n k).1 (riter P m n k).2.1 (riter P m n k).2.2 []).2.1
    rw [len_app, bitsIt_len P m n hm k, ← bits_len P m _ _ _ [] hm L2 L3]
    lib_nat

/-- **The code length is the number of examined plaquettes.** -/
theorem code_len (P : List (List Nat)) (m : List Bool) (n : List Nat) (hm : P.length = m.length) :
    (code P m n).length = cnt (riter P m n P.length).2.1 :=
  bitsIt_len P m n hm P.length

end AnimalLen

#print axioms AnimalLen.bits_len
#print axioms AnimalLen.len_app
#print axioms AnimalLen.cnt_falses
#print axioms AnimalLen.bitsIt_len
#print axioms AnimalLen.code_len

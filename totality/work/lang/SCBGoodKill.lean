/-
  lang/SCBGoodKill — SC_MAP step S11-B5i: the primitive vectors of the Lefschetz decomposition are killed by Λ, so
  the strings of lang/SCBLefDec are Lefschetz strings in the sense of lang/SCBString. In the graded model of
  lang/SCBLamHL (hard Lefschetz injectivity inj and Λ = 0 on weights 0, 1 as hypotheses, no sorry): if
  Good wt L m k ps with m + k = N, every p_t has Λ p_t = 0 (KGood, good_kill: weight ≥ 2 by
  lang/SCBPrimKill.prim_kill, weights 0 and 1 by hΛlow), and on the head string Λ L^(r+1) p_0 = (r + 1)(k − r) L^r p_0
  (head_string, lang/SCBString.lamL_string).
    KGood, good_kill, head_string
  Lean 4 core plus lang/SCBLefDec, lang/SCBPrimKill, lang/SCBString; proofs by hand (lib_nat), no axioms.
-/
import lang.SCBLefDec
import lang.SCBPrimKill
import lang.SCBString
import lib.Semi

namespace SCBGoodKill

open SCBLamHL SCBLefDec

/-- every p_t of the list is killed by Λ. -/
def KGood {I : Type} (Λ : (I → Int) → I → Int) : Nat → Nat → List (I → Int) → Prop
  | _, _, [] => True
  | m, k, p :: ps => Z (Λ p) ∧ ∀ m', m' + 2 = m → KGood Λ m' (k + 2) ps

/-- **Λ kills the primitive vectors of a Lefschetz decomposition.** -/
theorem good_kill {I : Type} (wt : I → Nat) (N : Nat) (L Λ H : (I → Int) → I → Int) (hL : Lin L)
    (hadd : ∀ (a b : I → Int) i, L (fun t => a t + b t) i = L a i + L b i)
    (hsm : ∀ (c : Int) (v : I → Int) i, L (fun j => c * v j) i = c * L v i)
    (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (hc : ∀ v i, L (Λ v) i - Λ (L v) i = H v i)
    (hH : ∀ e (v : I → Int), Hom wt e v → ∀ i, H v i = (Int.ofNat e - Int.ofNat N) * v i)
    (hΛ : Lin Λ) (hΛw : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ v))
    (hΛlow : ∀ (v : I → Int), Hom wt 0 v ∨ Hom wt 1 v → Z (Λ v))
    (inj : ∀ m k, m + k = N → ∀ v : I → Int, Hom wt m v → Z (it L k v) → Z v) :
    ∀ (ps : List (I → Int)) (m k : Nat), m + k = N → Good wt L m k ps → KGood Λ m k ps
  | [], _, _, _, _ => trivial
  | p :: ps, m, k, hN, ⟨hp, hprim, hrest⟩ => by
    refine ⟨?_, fun m' hm' => good_kill wt N L Λ H hL hadd hsm hLw hc hH hΛ hΛw hΛlow inj ps m' (k + 2) ?_ (hrest m' hm')⟩
    · match m, hN, hp with
      | 0, _, hp0 => exact hΛlow p (Or.inl hp0)
      | 1, _, hp1 => exact hΛlow p (Or.inr hp1)
      | m'' + 1 + 1, hN2, hp2 =>
        exact SCBPrimKill.prim_kill wt N L Λ H hL hadd hsm hLw hc hH hΛ hΛw inj m'' k
          (by rw [← hN2]; lib_nat) p hp2 hprim
    · rw [← hN, ← hm']
      lib_nat

/-- **Λ L^(r+1) p_0 = (r + 1)(k − r) L^r p_0 on the head string of a Lefschetz decomposition.** -/
theorem head_string {I : Type} (wt : I → Nat) (N : Nat) (L Λ H : (I → Int) → I → Int) (hL : Lin L)
    (hadd : ∀ (a b : I → Int) i, L (fun t => a t + b t) i = L a i + L b i)
    (hsm : ∀ (c : Int) (v : I → Int) i, L (fun j => c * v j) i = c * L v i)
    (hLw : ∀ e (v : I → Int), Hom wt e v → Hom wt (e + 2) (L v))
    (hc : ∀ v i, L (Λ v) i - Λ (L v) i = H v i)
    (hH : ∀ e (v : I → Int), Hom wt e v → ∀ i, H v i = (Int.ofNat e - Int.ofNat N) * v i)
    (hΛ : Lin Λ) (hΛw : ∀ e (v : I → Int), Hom wt (e + 2) v → Hom wt e (Λ v))
    (hΛlow : ∀ (v : I → Int), Hom wt 0 v ∨ Hom wt 1 v → Z (Λ v))
    (inj : ∀ m k, m + k = N → ∀ v : I → Int, Hom wt m v → Z (it L k v) → Z v)
    (p : I → Int) (ps : List (I → Int)) (m k : Nat) (hN : m + k = N) (hg : Good wt L m k (p :: ps)) (r : Nat)
    (i : I) : Λ (L (it L r p)) i = (Int.ofNat r + 1) * (Int.ofNat k - Int.ofNat r) * it L r p i := by
  have hk := (good_kill wt N L Λ H hL hadd hsm hLw hc hH hΛ hΛw hΛlow inj (p :: ps) m k hN hg).1
  subst hN
  exact SCBString.lamL_string wt m k L Λ H hL hsm hLw hc hH p hg.1 hk r i

end SCBGoodKill

#print axioms SCBGoodKill.KGood
#print axioms SCBGoodKill.good_kill
#print axioms SCBGoodKill.head_string

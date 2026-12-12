/-
  lib/FormDesc.lean — T46 shared library (G1583a): descent through a split prime from the Hecke packages.
  If F(x, y) = ℓ·m and (F, G) has an FPair at ℓ, the cover step puts ℓ ∣ B(x, y) (or B′), and B(x, y)/ℓ represents m
  by G — so the k-steps of a Thue descent come for free from the packages at the small split primes.

    desc_pair    FPair F G ℓ,  F(x, y) = ℓm  ⇒  ∃ u v, G(u, v) = m
    desc_tri     FTri F G H ℓ, F(x, y) = ℓm  ⇒  ∃ u v, G(u, v) = m ∨ H(u, v) = m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FormRel3

namespace LibFormDesc
open LibMod LibGcd LibIntBox LibNormPiA LibNormPiC LibFormCount LibFormRel LibFormRel3

theorem div_out {G : Int → Int → Int} {ℓ : Nat} (hℓ : 1 < ℓ) (hGs : ∀ k a b, G (k * a) (k * b) = k * k * G a b)
    {X Y F m : Int} (hG : G X Y = (ℓ : Int) * F) (hF : F = (ℓ : Int) * m)
    (hd : dB ℓ X = true) (he : dB ℓ Y = true) : ∃ u v, G u v = m := by
  obtain ⟨u, hu⟩ := dB_true hd
  obtain ⟨v, hv⟩ := dB_true he
  refine ⟨u, v, ?_⟩
  have hl := natCast_ne (Nat.lt_trans Nat.zero_lt_one hℓ)
  have e : (ℓ : Int) * ((ℓ : Int) * G u v) = (ℓ : Int) * ((ℓ : Int) * m) := by
    rw [show (ℓ : Int) * ((ℓ : Int) * G u v) = G ((ℓ : Int) * u) ((ℓ : Int) * v) by rw [hGs]; lib_int, ← hu, ← hv, hG, hF]
  exact cancel_int hl (cancel_int hl e)

theorem desc_pair {F G : Int → Int → Int} {ℓ : Nat} (P : FPair F G ℓ) {x y m : Int} (h : F x y = (ℓ : Int) * m) :
    ∃ u v, G u v = m := by
  cases P.cover x y ⟨m, h⟩ with
  | inl hB =>
    obtain ⟨d1, d2⟩ := LibTwoSqPiQ.and_split hB
    exact div_out P.hp1 P.hGs (P.hGB x y) h d1 d2
  | inr hB =>
    obtain ⟨d1, d2⟩ := LibTwoSqPiQ.and_split hB
    exact div_out P.hp1 P.hGs (P.hGB' x y) h d1 d2

theorem desc_tri {F G H : Int → Int → Int} {ℓ : Nat} (T : FTri F G H ℓ) {x y m : Int} (h : F x y = (ℓ : Int) * m) :
    ∃ u v, G u v = m ∨ H u v = m := by
  cases T.cover x y ⟨m, h⟩ with
  | inl hB =>
    obtain ⟨d1, d2⟩ := LibTwoSqPiQ.and_split hB
    obtain ⟨u, v, e⟩ := div_out T.hp1 T.hGs (T.hGB x y) h d1 d2
    exact ⟨u, v, Or.inl e⟩
  | inr hB =>
    obtain ⟨d1, d2⟩ := LibTwoSqPiQ.and_split hB
    obtain ⟨u, v, e⟩ := div_out T.hp1 T.hHs (T.hGB' x y) h d1 d2
    exact ⟨u, v, Or.inr e⟩

end LibFormDesc

#print axioms LibFormDesc.div_out
#print axioms LibFormDesc.desc_pair
#print axioms LibFormDesc.desc_tri

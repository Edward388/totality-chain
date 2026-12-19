/-
  lang/CompCong — elements of an integer layer congruent to θ have characteristic polynomial congruent to G
  (LGL P2d-0, K7c, MG9d-3c-3h). For the transposed multiplication matrix mulMatT (lang/CompMul) the congruence
  of lang/MulMatMod carries over with the indices exchanged: a + ι(M) c and a have entrywise congruent matrices
  (mmT_mod) and congruent characteristic polynomials (cpT_mod), and so do coordinatewise congruent elements
  (cpT_coord). With lang/CompMul.cp_theta (charPoly (mulMatT h θ) = h ++ [1] coefficientwise):
      coord_s b ≡ coord_s θ  (mod M) for all s   ⇒   charPoly (mulMatT h b) ≡ h ++ [1]  (mod M)       (cp_near)
  and, as coord_s θ = [s = 1] when deg G ≥ 2 (coord_theta), the same with the explicit coordinates (cp_near1).
    mmT_mod, cpT_mod, cpT_coord, pm_zero, coord_theta, cp_near, cp_near1
  Lean 4 core plus lang/CompMul; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.CompMul
import lib.IntRing
import lib.RingTac

namespace CompCong

open DetChain LibRing
open LibInt (intR)
open LocDich (intZT)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open NumField (cf PEqMod)
open GalRep (MatEqMod charPoly)
open CompMul (mulMatT)
open DetMulN (uv)

section
variable (h : List Int)

/-- **congruent elements have congruent transposed multiplication matrices.** -/
theorem mmT_mod (M : Int) (a c : QT intR intZT h) :
    MatEqMod M (mulMatT h ((qRing intR intZT h).add a ((qRing intR intZT h).mul ((iota intR intZT h).f M) c)))
      (mulMatT h a) :=
  MulMatMod.mat_mod M h.length h.length _ _ (fun i j => ⟨MulMat.Tcol intR intZT h c j i, by
    show MulMat.Tcol intR intZT h ((qRing intR intZT h).add a ((qRing intR intZT h).mul ((iota intR intZT h).f M) c)) j i
      - MulMat.Tcol intR intZT h a j i = M * MulMat.Tcol intR intZT h c j i
    rw [MulMatMod.tcol_shift]
    lib_int⟩)

/-- **and congruent characteristic polynomials.** -/
theorem cpT_mod (M : Int) (a c : QT intR intZT h) :
    PEqMod M (charPoly h.length
        (mulMatT h ((qRing intR intZT h).add a ((qRing intR intZT h).mul ((iota intR intZT h).f M) c))))
      (charPoly h.length (mulMatT h a)) :=
  CharPolyMod.charPoly_mod M h.length _ _ (mmT_mod h M a c)

/-- **coordinatewise congruent elements have congruent characteristic polynomials.** -/
theorem cpT_coord (M : Int) (a b : QT intR intZT h) (k : Nat → Int)
    (hk : ∀ s, MulMat.coord intR intZT h s b = MulMat.coord intR intZT h s a + M * k s) :
    PEqMod M (charPoly h.length (mulMatT h b)) (charPoly h.length (mulMatT h a)) := by
  rw [MulMatMod.coord_cong h M a b k hk]
  exact cpT_mod h M a (MulMat.Ssum intR intZT h h.length k)

end

/-- a coefficientwise equality is a congruence modulo every M. -/
theorem pm_zero (M : Int) (p q : List Int) (h0 : PEqMod 0 p q) : PEqMod M p q := fun i => by
  obtain ⟨k, e⟩ := h0 i
  exact ⟨0, by
    rw [e]
    lib_int⟩

/-- **coord_s θ = [s = 1]** when G has degree at least 2. -/
theorem coord_theta (h : List Int) (hl : 1 + 1 ≤ h.length) (s : Nat) :
    MulMat.coord intR intZT h s (theta intR intZT h) = cond (Nat.beq s 1) 1 0 := by
  have e : theta intR intZT h = MulMat.pwQ intR intZT h 1 := ((qRing intR intZT h).one_mul _).symm
  rw [e, NormScalar.coord_pw intR intZT h s 1 hl]
  exact CompMul.uv_beq 1 s

/-- **an element coordinatewise congruent to θ modulo M has characteristic polynomial ≡ G (mod M).** -/
theorem cp_near (h : List Int) (n : Nat) (hn : h.length = n + 1) (M : Int) (b : QT intR intZT h) (k : Nat → Int)
    (hk : ∀ s, MulMat.coord intR intZT h s b = MulMat.coord intR intZT h s (theta intR intZT h) + M * k s) :
    PEqMod M (charPoly (n + 1) (mulMatT h b)) (h ++ [1]) := by
  have h1 := cpT_coord h M (theta intR intZT h) b k hk
  rw [hn] at h1
  exact IrrEx.pm_trans M _ _ _ h1 (pm_zero M _ _ (CompMul.cp_theta h n hn))

/-- **the same with the coordinates of θ written out**: coord_s b = [s = 1] + M k_s. -/
theorem cp_near1 (h : List Int) (n : Nat) (hn : h.length = n + 1 + 1) (M : Int) (b : QT intR intZT h)
    (k : Nat → Int) (hk : ∀ s, MulMat.coord intR intZT h s b = cond (Nat.beq s 1) 1 0 + M * k s) :
    PEqMod M (charPoly (n + 1 + 1) (mulMatT h b)) (h ++ [1]) := by
  have hl : 1 + 1 ≤ h.length := by
    rw [hn]
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
  exact cp_near h (n + 1) hn M b k (fun s => by
    rw [coord_theta h hl s]
    exact hk s)

end CompCong

#print axioms CompCong.mmT_mod
#print axioms CompCong.cpT_mod
#print axioms CompCong.cpT_coord
#print axioms CompCong.pm_zero
#print axioms CompCong.coord_theta
#print axioms CompCong.cp_near
#print axioms CompCong.cp_near1

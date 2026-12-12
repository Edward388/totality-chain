/-
  lang/Sw4Defs — T51 / G4 (b1) at all n, (sw4) the terms of the double count: for n, k and a vector w ∈ O²,
    cind m a b   = [0 ≤ a, b < m, m | N(a + bθ) + 1]           (residues c of the j-stable lattices of level m)
    val k m a b v = [N x + N u = m k]                           (v = (x, y), u = −x̄ c + ȳ m, i.e. Q_c(v) = k)
    phi g m a b v = (x g, x h + y k)                            (the lattice vector)
    tt n g x a b = [x₁x₂ = n] · [g primary of norm x₁] · cind x₂ a b
    term          = tt · val · δ(w, phi v)
  and **a nonzero term carries all its conditions** (term_ne); the conditions give term = 1 (term_one).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.PointUniq
import lang.PointExist
import lang.CMult
import lang.RgBox
import lang.BijCount
import lang.UniqSum
import lib.RingTac
import lib.IntRing

namespace Sw4Defs

open FTAChain DetChain YMChain FiniteRecChain BijCount ZMod
open Euc11 (en)
open HermRed (ml cj)

local notation "Z" => LibInt.intR

def cind : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | M + 1, a, b => if a < M + 1 ∧ b < M + 1 then CMult.ind M (CMult.nf a b) else 0

def val (k : Int) (m a b : Nat) (v : P4) : Int :=
  if en v.1 + en (QSplit.u v.1 v.2 (PointUniq.cOf a b) (Int.ofNat m)) = Int.ofNat m * k then 1 else 0

def phi (g : Int × Int) (m a b : Nat) (v : P4) : P4 :=
  (ml v.1 g, PointUniq.W2 g (PointUniq.cOf a b) v.1 v.2 (Int.ofNat m))

def tt (n : Nat) (g : Int × Int) (x : Nat × Nat) (a b : Nat) : Int :=
  (Z).mul (delta Z (x.1 * x.2) n) ((Z).mul (RgBox.ind11 x.1 g) (cind x.2 a b))

def term (n : Nat) (k : Int) (w : P4) (g : Int × Int) (x : Nat × Nat) (a b : Nat) (v : P4) : Int :=
  (Z).mul (tt n g x a b) ((Z).mul (val k x.2 a b v) (delta Z w (phi g x.2 a b v)))

/-- the conditions of a nonzero term. -/
def Cond (n : Nat) (k : Int) (w : P4) (g : Int × Int) (x : Nat × Nat) (a b : Nat) (v : P4) : Prop :=
  x.1 * x.2 = n ∧ HeckeMult11.PD11 x.1 g ∧ (∃ M : Nat, x.2 = M + 1 ∧ a < M + 1 ∧ b < M + 1 ∧
    ∃ t, en (PointUniq.cOf a b) + 1 = Int.ofNat (M + 1) * t) ∧
  en v.1 + en (QSplit.u v.1 v.2 (PointUniq.cOf a b) (Int.ofNat x.2)) = Int.ofNat x.2 * k ∧
  w = phi g x.2 a b v

theorem of_ite {P : Prop} [Decidable P] (h : ¬ (if P then (1 : Int) else 0) = (Z).zero) : P := by
  by_cases hp : P
  · exact hp
  · exact absurd (ite_neg' (1 : Int) 0 hp) h

theorem of_delta {G : Type} [DecidableEq G] (a b : G) (h : ¬ delta Z a b = (Z).zero) : a = b := by
  unfold delta at h
  by_cases hp : a = b
  · exact hp
  · exact absurd (ite_neg' (Z).one (Z).zero hp) h

/-- (M + 1) | N(a + bθ) + 1 as an integer equation. -/
theorem t_of_md (M a b : Nat) (h : md M (CMult.nf a b) = 0) :
    ∃ t, en (PointUniq.cOf a b) + 1 = Int.ofNat (M + 1) * t := by
  obtain ⟨T, hT⟩ := md_zero_dv M _ h
  refine ⟨Int.ofNat T, ?_⟩
  have e : Int.ofNat (CMult.nf a b) = Int.ofNat (T * (M + 1)) := congrArg Int.ofNat hT
  calc en (PointUniq.cOf a b) + 1 = Int.ofNat (CMult.nf a b) := rfl
    _ = Int.ofNat (T * (M + 1)) := e
    _ = Int.ofNat T * Int.ofNat (M + 1) := rfl
    _ = Int.ofNat (M + 1) * Int.ofNat T := by lib_int

theorem cind_ne (m a b : Nat) (h : ¬ cind m a b = (Z).zero) :
    ∃ M : Nat, m = M + 1 ∧ a < M + 1 ∧ b < M + 1 ∧ ∃ t, en (PointUniq.cOf a b) + 1 = Int.ofNat (M + 1) * t := by
  cases m with
  | zero => exact absurd rfl h
  | succ M =>
    have h' : ¬ (if a < M + 1 ∧ b < M + 1 then CMult.ind M (CMult.nf a b) else 0) = (Z).zero := h
    by_cases hab : a < M + 1 ∧ b < M + 1
    · rw [ite_pos' _ _ hab] at h'
      exact ⟨M, rfl, hab.1, hab.2, t_of_md M a b (of_ite h')⟩
    · exact absurd (ite_neg' _ _ hab) h'

theorem term_ne (n : Nat) (k : Int) (w : P4) (g : Int × Int) (x : Nat × Nat) (a b : Nat) (v : P4)
    (h : ¬ term n k w g x a b v = (Z).zero) : Cond n k w g x a b v := by
  have h1 := UniqSum.left_ne _ _ h
  have h2 := UniqSum.right_ne _ _ h
  have h11 := UniqSum.left_ne _ _ h1
  have h12 := UniqSum.right_ne _ _ h1
  exact ⟨of_delta _ _ h11, of_ite (UniqSum.left_ne _ _ h12), cind_ne _ _ _ (UniqSum.right_ne _ _ h12),
    of_ite (UniqSum.left_ne _ _ h2), of_delta _ _ (UniqSum.right_ne _ _ h2)⟩

/-- the converse of t_of_md. -/
theorem md_of_t (M a b : Nat) (t : Int) (ht : en (PointUniq.cOf a b) + 1 = Int.ofNat (M + 1) * t) :
    md M (CMult.nf a b) = 0 := by
  have h : Int.ofNat (M + 1) * t = Int.ofNat ((a * a + a * b + 3 * (b * b)) + 1) := ht.symm
  obtain ⟨T, hT⟩ := PointExist.pos_factor (M + 1) t _ h
  rw [hT] at h
  have h' : CMult.nf a b = (T + 1) * (M + 1) :=
    (Int.ofNat.inj h).symm.trans (nmul_comm (M + 1) (T + 1))
  exact dv_md_zero M _ ⟨T + 1, h'⟩

theorem term_one (n : Nat) (k : Int) (w : P4) (g : Int × Int) (x : Nat × Nat) (a b : Nat) (v : P4)
    (h : Cond n k w g x a b v) : term n k w g x a b v = (Z).one := by
  obtain ⟨c1, c2, ⟨M, hM, ha, hb, t, ht⟩, c4, c5⟩ := h
  have hd : delta Z (x.1 * x.2) n = (Z).one := ite_pos' _ _ c1
  have hi : RgBox.ind11 x.1 g = (Z).one := ite_pos' _ _ c2
  have hc : cind x.2 a b = (Z).one := by
    rw [hM]
    show (if a < M + 1 ∧ b < M + 1 then CMult.ind M (CMult.nf a b) else 0) = (Z).one
    rw [ite_pos' _ _ (And.intro ha hb)]
    exact ite_pos' _ _ (md_of_t M a b t ht)
  have hv : val k x.2 a b v = (Z).one := ite_pos' _ _ c4
  have hδ : delta Z w (phi g x.2 a b v) = (Z).one := ite_pos' _ _ c5
  unfold term tt
  rw [hd, hi, hc, hv, hδ]
  lib_ring

end Sw4Defs

#print axioms Sw4Defs.cind
#print axioms Sw4Defs.val
#print axioms Sw4Defs.phi
#print axioms Sw4Defs.tt
#print axioms Sw4Defs.term
#print axioms Sw4Defs.Cond
#print axioms Sw4Defs.of_ite
#print axioms Sw4Defs.of_delta
#print axioms Sw4Defs.t_of_md
#print axioms Sw4Defs.cind_ne
#print axioms Sw4Defs.term_ne
#print axioms Sw4Defs.md_of_t
#print axioms Sw4Defs.term_one

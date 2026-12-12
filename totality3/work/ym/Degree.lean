/-
  ym/Degree — T45, cycle 66 (Lad1/2-inst, step 1): the touch-degree of a plaquette is bounded by link multiplicities.

    nthN q l        the multiplicity of link l in plaquette q (0 beyond the length)
    linkdeg P l     the number of plaquettes of P containing link l
    deg_bound       |{q ∈ P : q touches p}| ≤ Σ_{l : p_l ≠ 0} linkdeg P l
    deg_uniform     if p has at most s links and every link lies in at most m plaquettes, the degree is ≤ s · m
  On Z^d: s = 4, m = 2(d − 1), so Dg = 8(d − 1) suffices in AreaUpper / AreaG / GapG / GapH.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.GapH

namespace Degree

open Closure Factor Count PolyBound

def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: q, l + 1 => nthN q l

def linkdeg (P : List (List Nat)) (l : Nat) : Nat := cnt (P.map (fun q => nzb (nthN q l)))

def tl' : List Nat → List Nat
  | [] => []
  | _ :: q => q

def hd' : List Nat → Nat
  | [] => 0
  | a :: _ => a

theorem touch_cons (q : List Nat) (a : Nat) (p : List Nat) :
    touch q (a :: p) = ((nzb (hd' q) && nzb a) || touch (tl' q) p) := by
  cases q with
  | nil => show false = ((nzb 0 && nzb a) || touch [] p); rfl
  | cons b q => rfl

theorem cnt_mono_map (σ τ : List Nat → Bool) (h : ∀ q, σ q = true → τ q = true) :
    ∀ P : List (List Nat), cnt (P.map σ) ≤ cnt (P.map τ)
  | [] => Nat.le_refl 0
  | q :: P => by
    have ih := cnt_mono_map σ τ h P
    show cnt (σ q :: P.map σ) ≤ cnt (τ q :: P.map τ)
    cases e1 : σ q <;> cases e2 : τ q
    · exact ih
    · exact Nat.le_succ_of_le ih
    · rw [h q e1] at e2; exact absurd e2 Bool.noConfusion
    · exact Nat.succ_le_succ ih

/-- Sum of link degrees over the support of `p`, with link offset `k`. -/
def suppDeg (P : List (List Nat)) : Nat → List Nat → Nat
  | _, [] => 0
  | k, a :: p => (if nzb a = true then linkdeg P k else 0) + suppDeg P (k + 1) p

theorem linkdeg_shift (P : List (List Nat)) (k : Nat) :
    linkdeg (P.map tl') k = linkdeg P (k + 1) := by
  unfold linkdeg
  induction P with
  | nil => rfl
  | cons q P ih =>
    show cnt (nzb (nthN (tl' q) k) :: _) = cnt (nzb (nthN q (k + 1)) :: _)
    have e : nthN (tl' q) k = nthN q (k + 1) := by cases q <;> rfl
    rw [e]
    cases nzb (nthN q (k + 1))
    · exact ih
    · exact congrArg Nat.succ ih

theorem map_map' (f : List Nat → List Nat) (g : List Nat → Bool) : ∀ P : List (List Nat),
    (P.map f).map g = P.map (fun q => g (f q))
  | [] => rfl
  | q :: P => by show g (f q) :: (P.map f).map g = g (f q) :: _; rw [map_map' f g P]

theorem L_a (a : Nat) (p : List Nat) : ∀ P : List (List Nat),
    P.map (fun q => touch q (a :: p)) = P.map (fun q => (nzb (hd' q) && nzb a) || touch (tl' q) p)
  | [] => rfl
  | q :: P => by show touch q (a :: p) :: _ = _ :: _; rw [touch_cons, L_a a p P]

theorem L_b : ∀ P : List (List Nat), cnt (P.map (fun q => nzb (hd' q) && false)) = 0
  | [] => rfl
  | q :: P => by show cnt ((nzb (hd' q) && false) :: _) = 0; rw [Bool.and_false]; exact L_b P

theorem L_c : ∀ P : List (List Nat), P.map (fun q => nzb (hd' q) && true) = P.map (fun q => nzb (nthN q 0))
  | [] => rfl
  | q :: P => by
    show (nzb (hd' q) && true) :: _ = nzb (nthN q 0) :: _
    rw [Bool.and_true, L_c P]
    cases q <;> rfl

theorem L_d (P : List (List Nat)) : ∀ (k : Nat) (p : List Nat), suppDeg (P.map tl') k p = suppDeg P (k + 1) p
  | _, [] => rfl
  | k, b :: p => by
    show (if nzb b = true then linkdeg (P.map tl') k else 0) + suppDeg (P.map tl') (k + 1) p
      = (if nzb b = true then linkdeg P (k + 1) else 0) + suppDeg P (k + 1 + 1) p
    rw [linkdeg_shift, L_d P (k + 1) p]

theorem L_e : ∀ P : List (List Nat), cnt (P.map (fun q => touch q [])) = 0
  | [] => rfl
  | q :: P => by
    have e : touch q [] = false := by cases q <;> rfl
    show cnt (touch q [] :: _) = 0
    rw [e]; exact L_e P

/-- **Degree bound.** -/
theorem deg_bound : ∀ (p : List Nat) (P : List (List Nat)), cnt (P.map (fun q => touch q p)) ≤ suppDeg P 0 p
  | [], P => by rw [L_e]; exact Nat.le_refl 0
  | a :: p, P => by
    rw [L_a]
    refine Nat.le_trans (cnt_map_or (fun q => nzb (hd' q) && nzb a) (fun q => touch (tl' q) p) P) ?_
    have ih := deg_bound p (P.map tl')
    rw [map_map', L_d P 0 p] at ih
    show _ ≤ (if nzb a = true then linkdeg P 0 else 0) + suppDeg P 1 p
    refine Nat.add_le_add ?_ ih
    cases e : nzb a
    · rw [L_b]; exact Nat.le_refl 0
    · show cnt (P.map (fun q => nzb (hd' q) && true)) ≤ linkdeg P 0
      rw [L_c]; exact Nat.le_refl _

/-- **Uniform degree bound.** -/
theorem deg_uniform (P : List (List Nat)) (m : Nat) (hm : ∀ l, linkdeg P l ≤ m) :
    ∀ (k : Nat) (p : List Nat), suppDeg P k p ≤ cnt (p.map nzb) * m
  | _, [] => Nat.zero_le _
  | k, a :: p => by
    have ih := deg_uniform P m hm (k + 1) p
    show (if nzb a = true then linkdeg P k else 0) + suppDeg P (k + 1) p ≤ cnt (nzb a :: p.map nzb) * m
    cases e : nzb a
    · show 0 + _ ≤ cnt (p.map nzb) * m; rw [Nat.zero_add]; exact ih
    · show linkdeg P k + _ ≤ (cnt (p.map nzb) + 1) * m
      rw [Nat.succ_mul, Nat.add_comm (cnt (p.map nzb) * m)]
      exact Nat.add_le_add (hm k) ih

end Degree

#print axioms Degree.deg_bound
#print axioms Degree.deg_uniform

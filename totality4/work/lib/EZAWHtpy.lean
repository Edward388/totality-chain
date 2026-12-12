/-
  lib/EZAWHtpy.lean — T46 shared library: EZ ∘ AW is chain homotopic to the identity (cochain form;
  agent1 SC S4e, Künneth). With pr (p1 v) (p2 v) = v and the cone vertex vtx σ chosen freely,
  Hs (from lib/AcycHtpy, with Ts = ezawP from lib/EZAWCob) satisfies, for every n-simplex σ,
      (EZ ∘ AW)^* θ (σ) − θ (σ) = Hs n (δθ) σ + δ(Hs (n−1) θ) σ.
    ezaw_ext, ezaw_sub   ezawP is linear in θ
    ezaw_vertex          ezawP is the identity on vertices
    ezaw_htpy            the homotopy identity
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZAWCob
import lib.AcycHtpy

namespace LibEZAWHtpy
open DetChain LibRing LibSum SimpCup SimpCob LibShufPath LibAWEZ LibShufSign LibEZCobAux LibAWCob LibEZAWCob LibAcycHtpy

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat) (p1 p2 : Nat → Nat)

theorem ezaw_ext (n : Nat) (f g : List Nat → R) (h : ∀ τ, f τ = g τ) (σ : List Nat) :
    ezawP K pr p1 p2 n f σ = ezawP K pr p1 p2 n g σ :=
  sum_ext (toSemi K) _ _ (fun (e : Nat × Nat) => ezp_ext K pr e.1 e.2 f g h _ _) _

theorem ezaw_sub (n : Nat) (f g : List Nat → R) (σ : List Nat) :
    ezawP K pr p1 p2 n (fun τ => sub K (f τ) (g τ)) σ = sub K (ezawP K pr p1 p2 n f σ) (ezawP K pr p1 p2 n g σ) := by
  refine Eq.trans ?_ (sum_sub K _ _ _)
  exact sum_ext (toSemi K) _ _ (fun (e : Nat × Nat) => ezp_sub K pr e.1 e.2 f g _ _) _

theorem ezaw_vertex (hpr : ∀ v, pr (p1 v) (p2 v) = v) (θ : List Nat → R) :
    ∀ σ : List Nat, σ.length = 1 → ezawP K pr p1 p2 0 θ σ = θ σ := by
  intro σ h
  cases σ with
  | nil => exact absurd h (fun e => Nat.noConfusion e)
  | cons s t =>
    cases t with
    | cons _ _ => exact absurd h (fun e => Nat.noConfusion (Nat.succ.inj e))
    | nil =>
      show K.add (K.add (K.mul K.one (θ [pr (p1 s) (p2 s)])) K.zero) K.zero = θ [s]
      rw [hpr s]; lib_ring

/-- **(EZ ∘ AW)^* ≃ id**: the cone homotopy of lib/AcycHtpy for Ts = ezawP. -/
theorem ezaw_htpy (vtx : List Nat → Nat) (hpr : ∀ v, pr (p1 v) (p2 v) = v) (n : Nat) (θ : List Nat → R)
    (σ : List Nat) (hσ : σ.length = n + 1) :
    sub K (ezawP K pr p1 p2 n θ σ) (θ σ)
      = K.add (Hs K (ezawP K pr p1 p2) vtx n (cob K (n + 1) θ) σ) (Lo K (ezawP K pr p1 p2) vtx n θ σ) :=
  htpy K (ezawP K pr p1 p2) vtx (ezaw_ext K pr p1 p2) (ezaw_sub K pr p1 p2) (ezaw_vertex K pr p1 p2 hpr)
    (fun m θ' σ' h => ezaw_cob K pr p1 p2 m θ' σ' h) n θ σ hσ

end LibEZAWHtpy

#print axioms LibEZAWHtpy.ezaw_ext
#print axioms LibEZAWHtpy.ezaw_sub
#print axioms LibEZAWHtpy.ezaw_vertex
#print axioms LibEZAWHtpy.ezaw_htpy

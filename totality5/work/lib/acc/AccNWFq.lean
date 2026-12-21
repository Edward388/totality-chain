/-
  lib/acc/AccNWFq.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: the Nisan–Wigderson design
  bound for the explicit generator AccNWGen over F_p, p = 2m + 3 prime (q = k m + 1 with k m = 2(m+1)). The Horner
  value evq used by nwG is the value in Z/p of the lifted coefficient list, so the positions where two design sets
  S_p, S_p' (AccNWGen.setP) meet are the agreement points, and their number is below the number of coefficients
  whenever the lifted difference is not the zero list (AccNWDesign.nw_design with Z/p, LibZp.zp_noZD, LibFFInst).
    liftP, evq_bridge         lift to Z/p, evq p x = value of the lift at x
    agrN, len_agr_map         Nat agreement points and the matching count over Z/p
    nw_design_fp              |p| = |p'| = kk, Prime1 (k m), lifted difference nonzero ⇒ |agrN| < kk
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWRecon
import lib.FFInst
import lib.NatModBridge

namespace LibAccNWFq
open DetChain LibRing LibPoly LibMod LibZp LibEulerCrit LibLegSum LibFFInst LibAccNWDesign LibAccNWGen

variable (m : Nat)

def liftP : List Nat → List (ZN (k m))
  | [] => []
  | c :: p => mk (k m) c :: liftP p

theorem evq_bridge (x : Nat) : ∀ p : List Nat,
    evq (k m + 1) p x = (ev (znR (k m)) (liftP m p) (mk (k m) x)).val
  | [] => by
    show 0 = md (k m + 1) 0
    exact (md_of_lt (pos (k m)) (pos (k m))).symm
  | c :: p => by
    show (c + x * evq (k m + 1) p x) % (k m + 1) =
      md (k m + 1) (md (k m + 1) c + md (k m + 1) (md (k m + 1) x * (ev (znR (k m)) (liftP m p) (mk (k m) x)).val))
    rw [← evq_bridge x p, LibNatMod.mod_eq_md (pos (k m)), md_mul_l (pos (k m)), md_add_l (pos (k m)),
      md_add_r (pos (k m))]

def agrN (p p' : List Nat) : List Nat → List Nat
  | [] => []
  | x :: l => match Nat.decEq (evq (k m + 1) p x) (evq (k m + 1) p' x) with
    | isTrue _ => x :: agrN p p' l
    | isFalse _ => agrN p p' l

theorem val_inj {a b : ZN (k m)} (h : a = b) : a.val = b.val := congrArg Subtype.val h

section Gen
variable {R : Type} [DecidableEq R] (K : CRing R)

omit m in
theorem agr_t (p q : List R) (x : R) (l : List R) (h : ev K p x = ev K q x) :
    agr K p q (x :: l) = x :: agr K p q l := by
  show (match decEq (ev K p x) (ev K q x) with | isTrue _ => x :: agr K p q l | isFalse _ => agr K p q l) = _
  cases hd : decEq (ev K p x) (ev K q x) with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n

omit m in
theorem agr_f (p q : List R) (x : R) (l : List R) (h : ¬ ev K p x = ev K q x) :
    agr K p q (x :: l) = agr K p q l := by
  show (match decEq (ev K p x) (ev K q x) with | isTrue _ => x :: agr K p q l | isFalse _ => agr K p q l) = _
  cases hd : decEq (ev K p x) (ev K q x) with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

end Gen

theorem agrN_t (p p' : List Nat) (x : Nat) (l : List Nat) (h : evq (k m + 1) p x = evq (k m + 1) p' x) :
    agrN m p p' (x :: l) = x :: agrN m p p' l := by
  show (match Nat.decEq (evq (k m + 1) p x) (evq (k m + 1) p' x) with | isTrue _ => x :: agrN m p p' l | isFalse _ => agrN m p p' l) = _
  cases hd : Nat.decEq (evq (k m + 1) p x) (evq (k m + 1) p' x) with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n

theorem agrN_f (p p' : List Nat) (x : Nat) (l : List Nat) (h : ¬ evq (k m + 1) p x = evq (k m + 1) p' x) :
    agrN m p p' (x :: l) = agrN m p p' l := by
  show (match Nat.decEq (evq (k m + 1) p x) (evq (k m + 1) p' x) with | isTrue _ => x :: agrN m p p' l | isFalse _ => agrN m p p' l) = _
  cases hd : Nat.decEq (evq (k m + 1) p x) (evq (k m + 1) p' x) with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

theorem len_agr_map (p p' : List Nat) : ∀ L : List Nat,
    (agr (znR (k m)) (liftP m p) (liftP m p') (L.map (mk (k m)))).length = (agrN m p p' L).length
  | [] => rfl
  | x :: L => by
    have ih := len_agr_map p p' L
    show (agr (znR (k m)) (liftP m p) (liftP m p') (mk (k m) x :: L.map (mk (k m)))).length = _
    cases Nat.decEq (evq (k m + 1) p x) (evq (k m + 1) p' x) with
    | isTrue e' =>
      have e : ev (znR (k m)) (liftP m p) (mk (k m) x) = ev (znR (k m)) (liftP m p') (mk (k m) x) := by
        refine ext (k m) ?_
        rw [← evq_bridge, ← evq_bridge]; exact e'
      rw [agr_t _ _ _ _ _ e, agrN_t m p p' x L e']
      exact congrArg (· + 1) ih
    | isFalse n' =>
      have n : ¬ ev (znR (k m)) (liftP m p) (mk (k m) x) = ev (znR (k m)) (liftP m p') (mk (k m) x) := by
        intro e; apply n'; rw [evq_bridge, evq_bridge]; exact val_inj m e
      rw [agr_f _ _ _ _ _ n, agrN_f m p p' x L n']
      exact ih

/-- **The design bound for the explicit generator over F_p.** -/
theorem nw_design_fp (hp : Prime1 (k m)) (kk : Nat) (p p' : List Nat) (hl : p.length = kk) (hl' : p'.length = kk)
    (hpq : ¬ AllZ (znR (k m)) (diffP (znR (k m)) (liftP m p) (liftP m p'))) :
    (agrN m p p' (LibSum.rng (k m + 1))).length < kk := by
  have hlen : ∀ q : List Nat, (liftP m q).length = q.length := by
    intro q; induction q with
    | nil => rfl
    | cons _ q ih => exact congrArg (· + 1) ih
  have h := nw_design (znR (k m)) (zp_noZD (k m) hp) kk (liftP m p) (liftP m p') (allZN m) (dist_allZN m)
    ((hlen p).trans hl) ((hlen p').trans hl') hpq
  rw [← len_agr_map]
  exact h

end LibAccNWFq

#print axioms LibAccNWFq.evq_bridge
#print axioms LibAccNWFq.val_inj
#print axioms LibAccNWFq.agr_t
#print axioms LibAccNWFq.agr_f
#print axioms LibAccNWFq.agrN_t
#print axioms LibAccNWFq.agrN_f
#print axioms LibAccNWFq.len_agr_map
#print axioms LibAccNWFq.nw_design_fp

/-
  ym/Reyn — T45C-CL1-G-e step (e1): the conjugation average (Reynolds operator) of a polynomial in one matrix.
  For f in the coordinates of U (OnlyX) put
      R f (V) = ∫_G f(g V g*) dg,
  realised as the first-link partial integral (ym/HaarGenI.partC) of f with U replaced by X V X* (X the integrated
  matrix, V the second matrix, shifted back to the first after integration).  Every polynomial class function is its
  own average, so the averages of monomials are the candidate list for the character construction (power traces
  miss the Pfaffian-type invariants of SO(2n); YM_MAP CL1-G-e).
    conjM       X V X* as a coordinate matrix
    reyn        R f
    app_assoc'  list append is associative (structural, no axioms)
    partH_app   partH (p ++ q) = partH p ++ partH q
    shiftP_app  shiftP (p ++ q) = shiftP p ++ shiftP q
    subst_app'  subst s (p ++ q) = subst s p ++ subst s q
    reyn_add    R (f + f') = R f + R f' (as lists)
    ev_reyn     R f at the configuration c is h of g ↦ f(g V g*) with V read from c
    partC_ext, partC_add, partC_ideal0   the partial integral sees values, is additive, kills the equations of G
    reyn_class  (e2) R f = f for a class function f (f(X V X*) = f(V) modulo the equations of G on X)
  Lean 4 core only, no axioms.
-/
import ym.HaarGenJ
import ym.HaarGenE

namespace Reyn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI HaarGenJ

/-- X V X*, X = the first matrix, V = the second -/
def conjM (N : Nat) : CM :=
  cmMul N (cmMul N (cmVar N 0) (cmVar N (2 * N * N))) (cmStar (cmVar N 0))

theorem app_assoc' {α : Type} : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (app_assoc' a b c)

theorem partH_app (N : Nat) (h : MP → Q) : ∀ (p q : MP), partH N h (p ++ q) = partH N h p ++ partH N h q
  | [], _ => rfl
  | (c, m) :: r, q => by
    show mpAdd (partMono N h c m) (partH N h (r ++ q)) = mpAdd (partMono N h c m) (partH N h r) ++ partH N h q
    rw [partH_app N h r q]
    exact (app_assoc' _ _ _).symm

theorem shiftP_app (B : Nat) : ∀ (p q : MP), shiftP B (p ++ q) = shiftP B p ++ shiftP B q
  | [], _ => rfl
  | t :: r, q => congrArg (_ :: ·) (shiftP_app B r q)

theorem subst_app' (s : Nat → MP) : ∀ (p q : MP), subst s (p ++ q) = subst s p ++ subst s q
  | [], _ => rfl
  | (c, m) :: r, q => by
    show mpAdd (mpScale c [] (substMono s m)) (subst s (r ++ q)) =
      mpAdd (mpScale c [] (substMono s m)) (subst s r) ++ subst s q
    rw [subst_app' s r q]
    exact (app_assoc' _ _ _).symm

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- **the conjugation average** R f (V) = ∫ f(g V g*) dg -/
def reyn (f : MP) : MP := partC G h (atM G.N (conjM G.N) f)

theorem reyn_add (f f' : MP) : reyn G h (mpAdd f f') = mpAdd (reyn G h f) (reyn G h f') := by
  show shiftP _ (partH G.N h (subst _ (f ++ f'))) = shiftP _ (partH G.N h (subst _ f)) ++ shiftP _ (partH G.N h (subst _ f'))
  rw [subst_app', partH_app, shiftP_app]

include hh in
/-- **evaluation**: R f at the configuration c is the Haar integral of g ↦ f(g V g*), V read from c -/
theorem ev_reyn (f : MP) (c : List (Nat → Q)) :
    evC G.N (reyn G h f) c = h (specH G.N (restV G c) (atM G.N (conjM G.N) f)) :=
  ev_partC G h hh _ c

include hh in
/-- the partial integral only sees values -/
theorem partC_ext (F F' : MP) (e : ∀ c', evC G.N F c' = evC G.N F' c') (c : List (Nat → Q)) :
    evC G.N (partC G h F) c = evC G.N (partC G h F') c := by
  rw [ev_partC G h hh, ev_partC G h hh]
  exact hh.congr _ _ (specH_only _ _ _) (specH_only _ _ _) (fun σ => by rw [spec_ev, spec_ev]; exact e _)

theorem partC_add (F F' : MP) (c : List (Nat → Q)) :
    evC G.N (partC G h (mpAdd F F')) c = ratR.add (evC G.N (partC G h F) c) (evC G.N (partC G h F') c) := by
  show evC G.N (shiftP _ (partH G.N h (F ++ F'))) c = _
  rw [partH_app, shiftP_app]
  exact HaarGenE.evC_add G _ _ c

include hh in
/-- the partial integral of a combination of equations on the integrated matrix vanishes -/
theorem partC_ideal0 (c : List (Nat → Q)) : ∀ gs : List (Nat × MP × MP),
    (∀ g, g ∈ gs → g.1 = 0 ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1) → evC G.N (partC G h (idealP G gs)) c = ratR.zero
  | [], _ => rfl
  | g :: gs, hg => by
    show evC G.N (partC G h (mpAdd (mpMul (shiftB G g.1 g.2.1) g.2.2) (idealP G gs))) c = ratR.zero
    obtain ⟨e0, hG, hX⟩ := hg g (List.Mem.head _)
    rw [partC_add G h, e0, partC_gen0 G h hh g.2.1 hG hX g.2.2 c,
      partC_ideal0 c gs (fun g' h' => hg g' (List.Mem.tail _ h'))]
    q_ring

include hh in
/-- **(e2) the average fixes class functions**: if f(X V X*) agrees with f(V) up to equations of G on X, then
    R f = f (values at every configuration, V read from its head) -/
theorem reyn_class (f : MP) (gs : List (Nat × MP × MP))
    (hgs : ∀ g, g ∈ gs → g.1 = 0 ∧ g.2.1 ∈ G.all ∧ OnlyX G.N g.2.1)
    (hcls : ∀ c', evC G.N (atM G.N (conjM G.N) f) c' = evC G.N (mpAdd (shiftB G 1 f) (idealP G gs)) c')
    (c : List (Nat → Q)) :
    evC G.N (reyn G h f) c = evC G.N (shiftB G 0 f) c := by
  show evC G.N (partC G h (atM G.N (conjM G.N) f)) c = _
  rw [partC_ext G h hh _ _ hcls c, partC_add G h, partC_ideal0 G h hh c gs hgs,
    partC_const G h hh (shiftB G 1 f) c (evC G.N (shiftB G 0 f) c) (fun σ => evC_shiftB_cons G 0 f σ c)]
  q_ring

end

end Reyn

#print axioms Reyn.app_assoc'
#print axioms Reyn.partH_app
#print axioms Reyn.shiftP_app
#print axioms Reyn.subst_app'
#print axioms Reyn.reyn_add
#print axioms Reyn.ev_reyn
#print axioms Reyn.partC_ext
#print axioms Reyn.partC_add
#print axioms Reyn.partC_ideal0
#print axioms Reyn.reyn_class

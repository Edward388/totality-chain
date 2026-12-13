/-
  lang/HSplitC — a polynomial splits along a whole list of pairwise distinct approximate roots (LGL P2d-0, T4, K7c,
  MG9d-2b, toward AlgClos.Tower.galois). Over a commutative ring, let every t in the list T be an approximate root
  of H up to m, H(t) = m e_t, and let any two entries be distinct up to D: for t before s in T there are b, E
  with b (t − s) = D + m E (AllPair). Then for some k
      D^k · H = Π_(t ∈ T) (x − t) · Q + m · E                                                     (split_all)
  The product of the pair relations inverts P_L(t) up to D^|L| (prod_inv); then lang/HSplitB.split_step adds the
  roots one at a time.
    PairInv, AllPair, AllRoot, pw_add, evP_one, evP_lin, prod_inv, split_all
  Lean 4 core plus lang/HSplitB; proofs by hand (lib_ring), no axioms.
-/
import lang.HSplitB
import lib.RingTac

namespace HSplitC

open DetChain LibRing
open LibPoly (ev)
open Found.Mot60 (ZTest PolT mk polRing)
open HSplitB (evP lin cst lprod Split evP_mk evP_mul evP_cst split_nil split_step)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- t is distinct from every s in L up to D: b (t − s) = D + m E. -/
def PairInv (m D t : R) (L : List R) : Prop :=
  ∀ s : R, s ∈ L → Exists fun b : R => Exists fun E : R => K.mul b (K.add t (K.neg s)) = K.add D (K.mul m E)

/-- every entry is distinct from all later entries, up to D. -/
def AllPair (m D : R) : List R → Prop
  | [] => True
  | t :: T => PairInv K m D t T ∧ AllPair m D T

/-- every entry is an approximate root of H up to m. -/
def AllRoot (m : R) (H : List R) (T : List R) : Prop :=
  ∀ t : R, t ∈ T → Exists fun e : R => ev K H t = K.mul m e

theorem pw_add (a : R) (k : Nat) : ∀ n : Nat, pw K a (k + n) = K.mul (pw K a k) (pw K a n)
  | 0 => by
    show pw K a k = K.mul (pw K a k) K.one
    lib_ring
  | n + 1 => by
    show K.mul (pw K a (k + n)) a = K.mul (pw K a k) (K.mul (pw K a n) a)
    rw [pw_add a k n]
    lib_ring

theorem evP_one (t : R) : evP K Z (polRing K Z).one t = K.one := evP_cst K Z K.one t

theorem evP_lin (s t : R) : evP K Z (lin K Z s) t = K.add t (K.neg s) := by
  rw [lin, evP_mk]
  show K.add (K.neg s) (K.mul t (K.add K.one (K.mul t K.zero))) = K.add t (K.neg s)
  lib_ring

/-- **the pair relations invert P_L(t) up to D^|L|.** -/
theorem prod_inv (m D t : R) : ∀ L : List R, PairInv K m D t L →
    Exists fun B : R => Exists fun F : R => K.mul B (evP K Z (lprod K Z L) t) = K.add (pw K D L.length) (K.mul m F)
  | [], _ => ⟨K.one, K.zero, by
      show K.mul K.one (evP K Z (polRing K Z).one t) = K.add K.one (K.mul m K.zero)
      rw [evP_one]
      lib_ring⟩
  | s :: L, h => by
    obtain ⟨b, E, hb⟩ := h s (List.Mem.head L)
    obtain ⟨B, F, hB⟩ := prod_inv m D t L (fun s' hs' => h s' (List.Mem.tail s hs'))
    refine ⟨K.mul b B, K.add (K.add (K.mul E (pw K D L.length)) (K.mul D F)) (K.mul (K.mul m E) F), ?_⟩
    show K.mul (K.mul b B) (evP K Z ((polRing K Z).mul (lin K Z s) (lprod K Z L)) t)
      = K.add (K.mul (pw K D L.length) D) (K.mul m _)
    rw [evP_mul, evP_lin]
    have e : K.mul (K.mul b B) (K.mul (K.add t (K.neg s)) (evP K Z (lprod K Z L) t))
        = K.mul (K.mul b (K.add t (K.neg s))) (K.mul B (evP K Z (lprod K Z L) t)) := by lib_ring
    rw [e, hb, hB]
    lib_ring

/-- **H splits along a list of pairwise distinct approximate roots**, up to a power of D. -/
theorem split_all (m D : R) (H : List R) : ∀ T : List R, AllPair K m D T → AllRoot K m H T →
    Exists fun k : Nat => Split K Z m (pw K D k) H T
  | [], _, _ => ⟨0, split_nil K Z m H⟩
  | t :: T, hp, hr => by
    obtain ⟨k, hk⟩ := split_all m D H T hp.2 (fun s hs => hr s (List.Mem.tail t hs))
    obtain ⟨e, he⟩ := hr t (List.Mem.head T)
    obtain ⟨B, F, hB⟩ := prod_inv K Z m D t T hp.1
    exact ⟨k + T.length, by
      have hs := split_step K Z m (pw K D k) (pw K D T.length) B F e t H T hk he hB
      rw [← pw_add K D k T.length] at hs
      exact hs⟩

end

end HSplitC

#print axioms HSplitC.pw_add
#print axioms HSplitC.evP_one
#print axioms HSplitC.evP_lin
#print axioms HSplitC.prod_inv
#print axioms HSplitC.split_all

/-
  lib/TaylorShift.lean — T46 shared library: the Taylor shift p(x) ↦ p(x + t) on coefficient lists
  (any commutative ring), computed by Horner: taylor t (a :: p) = a + (x + t) · taylor t p.
    ev_taylor        ev (taylor t p) x = ev p (x + t)
    len_taylor       |taylor t p| = |p|
    cf_taylor_top    the top coefficient is unchanged (monic stays monic)
    res_shift_taylor translation invariance for split f with g_t = taylor t g (lib/ResShift.res_shift)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResShift
import lib.ResMulG
import lib.CfMul
import lib.ResTop

namespace LibTaylorShift
open DetChain LibRing LibDet LibPoly LibSylvRes LibSylvScal LibCfMul LibResRoots LibResShift

variable {R : Type} (K : CRing R)

def taylor (t : R) : List R → List R
  | [] => []
  | a :: p => addP K [a] (addP K (K.zero :: taylor t p) (mulC K t (taylor t p)))

theorem ev_taylor (t x : R) : ∀ p : List R, ev K (taylor K t p) x = ev K p (K.add x t)
  | [] => rfl
  | a :: p => by
    show ev K (addP K [a] (addP K (K.zero :: taylor K t p) (mulC K t (taylor K t p)))) x = K.add a (K.mul (K.add x t) (ev K p (K.add x t)))
    rw [ev_addP, ev_addP, ev_mulC]
    show K.add (K.add a (K.mul x K.zero)) (K.add (K.add K.zero (K.mul x (ev K (taylor K t p) x))) (K.mul t (ev K (taylor K t p) x))) = _
    rw [ev_taylor t x p]
    lib_ring

theorem len_taylor (t : R) : ∀ p : List R, (taylor K t p).length = p.length
  | [] => rfl
  | a :: p => by
    show (addP K [a] (addP K (K.zero :: taylor K t p) (mulC K t (taylor K t p)))).length = p.length + 1
    have h1 : (mulC K t (taylor K t p)).length = p.length := (LibResMulG.len_mapC K t _).trans (len_taylor t p)
    have h2 : (addP K (K.zero :: taylor K t p) (mulC K t (taylor K t p))).length = p.length + 1 := by
      rw [LibResMulG.len_addP_ge K _ _ (by rw [h1]; show p.length ≤ (taylor K t p).length + 1; rw [len_taylor t p]; exact Nat.le_succ _)]
      exact congrArg Nat.succ (len_taylor t p)
    rw [LibResMulG.len_addP_le' K _ _ (by rw [h2]; exact Nat.succ_le_succ (Nat.zero_le _)), h2]

theorem cf_taylor_top (t : R) : ∀ (p : List R) (m : Nat), p.length = m + 1 → cf K (taylor K t p) m = cf K p m
  | [], _, h => absurd h (fun h => nomatch h)
  | a :: p, 0, h => by
    have hp : p = [] := by
      cases p with
      | nil => rfl
      | cons _ _ => exact absurd (Nat.succ.inj h) (fun h => nomatch h)
    subst hp
    show cf K (addP K [a] (addP K [K.zero] [])) 0 = a
    show K.add a K.zero = a
    lib_ring
  | a :: p, m + 1, h => by
    have hp : p.length = m + 1 := Nat.succ.inj h
    show cf K (addP K [a] (addP K (K.zero :: taylor K t p) (mulC K t (taylor K t p)))) (m + 1) = cf K p m
    rw [cf_addP, cf_addP, cf_mulC, LibResTop.cf_ge K (taylor K t p) (m + 1) (by rw [len_taylor, hp]; exact Nat.le_refl _)]
    show K.add K.zero (K.add (cf K (taylor K t p) m) (K.mul t K.zero)) = _
    rw [cf_taylor_top t p m hp]
    lib_ring

/-- **Res(f(x + t), g(x + t)) = Res(f, g)** for split f, with g(x + t) computed by taylor. -/
theorem res_shift_taylor (n : Nat) (g : List R) (hg : g.length = n + 1) (t a : R) (as : List R) :
    det K (n + (as.length + 1)) (sylv K n (prodLin K (subL K t (a :: as))) (taylor K t g))
      = det K (n + (as.length + 1)) (sylv K n (prodLin K (a :: as)) g) :=
  res_shift K n g (taylor K t g) hg ((len_taylor K t g).trans hg) t (fun x => ev_taylor K t x g) a as

theorem demo_taylor : taylor LibInt.intR 1 [1, 2, 1] = [4, 4, 1] := by rfl

end LibTaylorShift

#print axioms LibTaylorShift.ev_taylor
#print axioms LibTaylorShift.len_taylor
#print axioms LibTaylorShift.cf_taylor_top
#print axioms LibTaylorShift.res_shift_taylor
#print axioms LibTaylorShift.demo_taylor

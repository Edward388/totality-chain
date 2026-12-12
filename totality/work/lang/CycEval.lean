/-
  lang/CycEval — T49/T54 (general ℓ = n + 1): **evaluation of ℤ[ζ_ℓ] = ℤ[C_ℓ]/(N) at z**, for z in any ring E with
  z^ℓ = 1 and Σ_(a<ℓ) z^a = 0 (e.g. a Teichmüller root in ℤ/p²):
    rng_gs, sum_L      Σ_(a ∈ C_ℓ) z^a = Σ_(i<ℓ) z^i
    phz_red            φ_z(red w) = φ_z(w)  (φ_z kills N)
    ev, ev_add, ev_mul, ev_one, ev_zero, ev_q      ev = φ_z on normal forms is a ring map, ev([v]) = φ_z(v)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.CycUnit
import lang.CycEis

namespace CycEval

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open LibRing (castZ castN)

variable {S : Type} (E : CRing S) (n : Nat) (z : S)

theorem rng_gs : ∀ k, sumK E (fun i => pw E z i) (CycUnit.rng k) = CycChar.gs E z k
  | 0 => rfl
  | k + 1 => by
    show sumK E (fun i => pw E z i) (CycUnit.rng k ++ [k]) = E.add (pw E z k) (CycChar.gs E z k)
    rw [sumK_append, rng_gs k]
    show E.add (CycChar.gs E z k) (E.add (pw E z k) E.zero) = _
    lib_ring

theorem sum_L (hz : pw E z (n + 1) = E.one) : sumK E (fun a : Zp n => pw E z a.val) (L n) = CycChar.gs E z (n + 1) :=
  ((CycUnit.sum_allZ n E (fun a => pw E z a.val) (n + 1)).trans
    (sumK_ext E _ _ (fun i => GEval.pw_md E n z hz i) (CycUnit.rng (n + 1)))).trans (rng_gs E z (n + 1))

theorem cast_add (x y : Int) : castZ E (LibInt.intR.add x y) = E.add (castZ E x) (castZ E y) := IntCast.castZ_add E x y
theorem cast_neg (x : Int) : castZ E (LibInt.intR.neg x) = E.neg (castZ E x) := HasseDavenport.castZ_neg E x

/-- **φ_z kills N**: φ_z(red w) = φ_z(w). -/
theorem phz_red (hz : pw E z (n + 1) = E.one) (hs : CycChar.gs E z (n + 1) = E.zero) (w : V Int (n + 1)) :
    CycEis.phz E n z (CycRing.red LibInt.intR n w) = CycEis.phz E n z w := by
  show sumK E (fun a => E.mul (gt E n (GEval.gmap LibInt.intR n (castZ E) (CycRing.red LibInt.intR n w)) a) (pw E z a.val)) (L n) =
    sumK E (fun a => E.mul (gt E n (GEval.gmap LibInt.intR n (castZ E) w) a) (pw E z a.val)) (L n)
  have e : ∀ a : Zp n, E.mul (gt E n (GEval.gmap LibInt.intR n (castZ E) (CycRing.red LibInt.intR n w)) a) (pw E z a.val) =
      E.add (E.mul (gt E n (GEval.gmap LibInt.intR n (castZ E) w) a) (pw E z a.val))
        (E.mul (E.neg (castZ E (gt LibInt.intR n w (CycRing.top n)))) (pw E z a.val)) := fun a => by
    unfold GEval.gmap
    rw [gt_tb, gt_tb, CycRing.gt_red, cast_add, cast_neg]
    lib_ring
  have e2 : sumK E (fun a : Zp n => E.mul (E.neg (castZ E (gt LibInt.intR n w (CycRing.top n)))) (pw E z a.val)) (L n) = E.zero :=
    (mul_sumK E (E.neg (castZ E (gt LibInt.intR n w (CycRing.top n)))) (fun a : Zp n => pw E z a.val) (L n)).symm.trans
      (by rw [sum_L E n z hz, hs]; lib_ring)
  rw [sumK_ext E _ _ e (L n), sumK_add, e2]
  lib_ring

/-- evaluation on normal forms. -/
def ev (v : CycRing.C LibInt.intR n) : S := CycEis.phz E n z v.val

theorem ev_q (hz : pw E z (n + 1) = E.one) (hs : CycChar.gs E z (n + 1) = E.zero) (v : V Int (n + 1)) :
    ev E n z (CycRing.qmap LibInt.intR n v) = CycEis.phz E n z v :=
  phz_red E n z hz hs v

theorem ev_add (a b : CycRing.C LibInt.intR n) :
    ev E n z ((CycRing.cyc LibInt.intR n).add a b) = E.add (ev E n z a) (ev E n z b) :=
  CycEis.phz_add E n z a.val b.val

theorem ev_mul (hz : pw E z (n + 1) = E.one) (hs : CycChar.gs E z (n + 1) = E.zero) (a b : CycRing.C LibInt.intR n) :
    ev E n z ((CycRing.cyc LibInt.intR n).mul a b) = E.mul (ev E n z a) (ev E n z b) :=
  (phz_red E n z hz hs (gmul LibInt.intR n a.val b.val)).trans (CycEis.phz_mul E n z hz a.val b.val)

theorem ev_one (hz : pw E z (n + 1) = E.one) (hs : CycChar.gs E z (n + 1) = E.zero) :
    ev E n z (CycRing.cyc LibInt.intR n).one = E.one :=
  (phz_red E n z hz hs (gone LibInt.intR n)).trans (CycEis.phz_one E n z)

theorem ev_zero : ev E n z (CycRing.cyc LibInt.intR n).zero = E.zero := CycEis.phz_zero E n z

end CycEval

#print axioms CycEval.rng_gs
#print axioms CycEval.sum_L
#print axioms CycEval.cast_add
#print axioms CycEval.cast_neg
#print axioms CycEval.phz_red
#print axioms CycEval.ev_q
#print axioms CycEval.ev_add
#print axioms CycEval.ev_mul
#print axioms CycEval.ev_one
#print axioms CycEval.ev_zero

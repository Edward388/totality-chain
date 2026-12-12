/-
  lib/SylvResZ.lean — T46 shared library: integer resultants as a no-common-root certificate in any ring
  (agent1 Trager norms, agent2 coverings: compute Res over Int by decide, transport by castZ).
    cf_map, castZ_sylv     castZ commutes with coefficients and the Sylvester matrix
    len_map                |p.map φ| = |p|
    castZ_res              castZ (Res_Z(f, g)) = Res_K(castZ f, castZ g)
    int_res_root           x a common root of castZ f, castZ g ⇒ castZ (Res_Z(f, g)) = 0
    int_res_no_root        castZ (Res_Z(f, g)) ≠ 0 ⇒ castZ f, castZ g have no common root
    int_res_div            x a common root ⇒ castZ r ∈ t^N R for every t, N (so castZ r ∉ t^N R excludes a common root)
    demo_res2              Res(x² − 2, x − 1) = −1 (by decide)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SylvRes
import lib.AlgEqTest
import lib.DetHom

namespace LibSylvResZ
open DetChain LibRing LibSum LibSemi LibDet LibPoly LibDetPolyList LibSylvRes

variable {R : Type} (K : CRing R)

theorem cf_map {S T : Type} (A : CRing S) (B : CRing T) (φ : S → T) (hz : φ A.zero = B.zero) :
    ∀ (p : List S) (k : Nat), φ (cf A p k) = cf B (p.map φ) k
  | [], _ => hz
  | _ :: _, 0 => rfl
  | _ :: p, k + 1 => cf_map A B φ hz p k

theorem len_map {S T : Type} (φ : S → T) : ∀ p : List S, (p.map φ).length = p.length
  | [] => rfl
  | _ :: p => by show (p.map φ).length + 1 = p.length + 1; rw [len_map φ p]

theorem castZ_sylv (n : Nat) (f g : List Int) (i k : Nat) :
    castZ K (sylv LibInt.intR n f g i k) = sylv K n (f.map (castZ K)) (g.map (castZ K)) i k := by
  show castZ K (cf LibInt.intR (cond (Nat.blt i n) (zeros LibInt.intR i ++ f) (zeros LibInt.intR (i - n) ++ g)) k)
    = cf K (cond (Nat.blt i n) (zeros K i ++ f.map (castZ K)) (zeros K (i - n) ++ g.map (castZ K))) k
  rw [cf_map LibInt.intR K (castZ K) rfl]
  cases Nat.blt i n with
  | true => show cf K ((zeros LibInt.intR i ++ f).map (castZ K)) k = _; rw [LibDetPolyMap.map_zeros_app LibInt.intR K (castZ K) rfl]; rfl
  | false => show cf K ((zeros LibInt.intR (i - n) ++ g).map (castZ K)) k = _; rw [LibDetPolyMap.map_zeros_app LibInt.intR K (castZ K) rfl]; rfl

/-- **castZ (Res_Z(f, g)) = Res_K(castZ f, castZ g).** -/
theorem castZ_res (N n : Nat) (f g : List Int) :
    castZ K (det LibInt.intR N (sylv LibInt.intR n f g)) = det K N (sylv K n (f.map (castZ K)) (g.map (castZ K))) := by
  rw [LibDetHom.det_map LibInt.intR K (castZ K) (fun x y => LibCastZ.castZ_add K x y) (fun x y => LibCastZ.castZ_mul K x y)
    (fun x => LibCastZ.castZ_neg K x) rfl (LibAlgEqTest.castZ_one K) N]
  exact det_ext K N _ _ (fun i j _ _ => castZ_sylv K n f g i j)

/-- **An integer resultant vanishes in K at a common root.** -/
theorem int_res_root (m n : Nat) (f g : List Int) (hf : f.length = m + 1) (hg : g.length = n + 1) (x : R) (hN : 0 < n + m)
    (h1 : ev K (f.map (castZ K)) x = K.zero) (h2 : ev K (g.map (castZ K)) x = K.zero) :
    castZ K (det LibInt.intR (n + m) (sylv LibInt.intR n f g)) = K.zero := by
  rw [castZ_res]
  exact sylv_common_root K m n _ _ (by rw [len_map, hf]) (by rw [len_map, hg]) x hN h1 h2

/-- **No common root when the integer resultant survives in K.** -/
theorem int_res_no_root (m n : Nat) (f g : List Int) (hf : f.length = m + 1) (hg : g.length = n + 1) (hN : 0 < n + m)
    (r : Int) (hr : det LibInt.intR (n + m) (sylv LibInt.intR n f g) = r) (hne : ¬ castZ K r = K.zero) (x : R)
    (h1 : ev K (f.map (castZ K)) x = K.zero) : ¬ ev K (g.map (castZ K)) x = K.zero := fun h2 =>
  hne (hr ▸ int_res_root K m n f g hf hg x hN h1 h2)

/-- **t-adic form**: a common root puts castZ r in every t^N R. -/
theorem int_res_div (m n : Nat) (f g : List Int) (hf : f.length = m + 1) (hg : g.length = n + 1) (hN : 0 < n + m)
    (r : Int) (hr : det LibInt.intR (n + m) (sylv LibInt.intR n f g) = r) (t : R) (Ne : Nat) (x : R)
    (h1 : ev K (f.map (castZ K)) x = K.zero) (h2 : ev K (g.map (castZ K)) x = K.zero) :
    LibFrobLift.Div K t Ne (castZ K r) :=
  ⟨K.zero, by rw [← hr, int_res_root K m n f g hf hg x hN h1 h2]; lib_ring⟩

/-- **Example**: Res(x² − 2, x − 1) = −1, so x² − 2 and x − 1 have no common root in any nonzero ring. -/
theorem demo_res2 : det LibInt.intR (1 + 2) (sylv LibInt.intR 1 [-2, 0, 1] [-1, 1]) = -1 := by decide

end LibSylvResZ

#print axioms LibSylvResZ.cf_map
#print axioms LibSylvResZ.len_map
#print axioms LibSylvResZ.castZ_sylv
#print axioms LibSylvResZ.castZ_res
#print axioms LibSylvResZ.int_res_root
#print axioms LibSylvResZ.int_res_no_root
#print axioms LibSylvResZ.int_res_div
#print axioms LibSylvResZ.demo_res2

/-
  lib/VandEval.lean — T46 shared library (G1634): evaluation of R[x]/(G) at roots in matrix form.
  For a ring map φ : R → S and roots z_0, …, z_N of G^φ, with V_{jk} = z_j^k,
  (V·φ(M_A))_{jm} = A(z_j)·z_j^m, i.e. V·φ(M_A) = diag(A(z_j))·V; with row scaling det(V·φ(M_A)) = Π_j A(z_j)·det V.

    evS_sum      evS f n = Σ_{k<n} φ(f k) z^k
    evq_t        evaluation sends t to z
    vand_row     (V·φ(M_A))_{jm} = A(z_j)·z_j^m
    pF           Π_{i<n} c_i (front recursion, as diagProd)
    det_rscale   det(c_i·A_{ij}) = (Π c_i)·det A
    det_vand_eval det V · φ(N(A)) = (Π_j A(z_j)) · det V
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormHom
import lib.QuotEval
import lib.FrobCyc
import lib.VandDet
import lib.DetMul

namespace LibVandEval
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibKumRing LibKumFrob LibMonicQuot LibQMono LibSum LibSemi LibMat LibDet
  LibLegSum LibQNorm LibQuotEval LibHeckeHom

/-- Π_{i<n} c_i, front recursion -/
def pF {S : Type} (L : CRing S) (c : Nat → S) : Nat → S
  | 0 => L.one
  | n + 1 => L.mul (c 0) (pF L (fun i => c (i + 1)) n)

section Scale
variable {S : Type} (L : CRing S)

/-- **Row scaling: det(c_i·A_{ij}) = (Π c_i)·det A.** -/
theorem det_rscale : ∀ (n : Nat) (c : Nat → S) (A : Nat → Nat → S),
    det L n (fun i j => L.mul (c i) (A i j)) = L.mul (pF L c n) (det L n A)
  | 0, _, _ => by show L.one = L.mul L.one L.one; lib_ring
  | n + 1, c, A => by
    show sum (toSemi L) (fun j => L.mul (L.mul (LibDet.sg L j) (L.mul (c 0) (A 0 j))) (det L n (minor (fun i j => L.mul (c i) (A i j)) j))) (rng (n + 1))
      = L.mul (L.mul (c 0) (pF L (fun i => c (i + 1)) n)) (sum (toSemi L) (fun j => L.mul (L.mul (LibDet.sg L j) (A 0 j)) (det L n (minor A j))) (rng (n + 1)))
    refine Eq.trans ?_ (mul_sum (toSemi L) (L.mul (c 0) (pF L (fun i => c (i + 1)) n)) _ (rng (n + 1))).symm
    apply sum_ext (toSemi L); intro j
    have e := det_rscale n (fun i => c (i + 1)) (minor A j)
    rw [show det L n (minor (fun i j => L.mul (c i) (A i j)) j) = det L n (fun i k => L.mul (c (i + 1)) (minor A j i k)) from rfl, e]
    show _ = L.mul (L.mul (c 0) (pF L (fun i => c (i + 1)) n)) (L.mul (L.mul (LibDet.sg L j) (A 0 j)) (det L n (minor A j)))
    generalize c 0 = a; generalize pF L (fun i => c (i + 1)) n = b; generalize LibDet.sg L j = s; generalize A 0 j = x
    generalize det L n (minor A j) = d; lib_ring

end Scale

section Eval
variable {R S : Type} (K : CRing R) (L : CRing S) (φ : R → S) (hφ : IsHom K L φ)

theorem evS_sum (z : S) (f : Nat → R) : ∀ n, evS L φ z f n = sum (toSemi L) (fun k => L.mul (φ (f k)) (pw L z k)) (rng n)
  | 0 => rfl
  | n + 1 => by
    rw [sum_rng_succ (toSemi L), ← evS_sum z f n]; rfl

include hφ in
/-- **t ↦ z.** -/
theorem evq_t (N : Nat) (hN : 1 ≤ N) (z : S) : evq K L φ z N (tt K N) = z := by
  obtain ⟨n, hn⟩ : ∃ n, N = n + 1 := match N, hN with | n + 1, _ => ⟨n, rfl⟩
  show evS L φ z (coeff K N (mono K N 1 K.one)) (N + 1) = z
  rw [evS_ext L φ z _ _ (coeff_mono K K.one hN), hn]
  show evS L φ z (sh K (dl K K.one)) (n + 1 + 1) = z
  rw [evS_sh K L φ hφ z, evS_dl K L φ hφ z, hφ.2.1]
  generalize z = a; lib_ring

variable (N : Nat) (g : Nat → R) (hg : Supp K g (N + 1)) (z : Nat → S)
  (hz : ∀ j, j < N + 1 → L.add (evS L φ (z j) g (N + 1)) (pw L (z j) (N + 1)) = L.zero)

include hφ hz in
/-- **(V·φ(M_A))_{jm} = A(z_j)·z_j^m.** -/
theorem vand_row (hN : 1 ≤ N) (A : TP R N) (j m : Nat) (hj : j < N + 1) :
    mmul (toSemi L) (N + 1) (LibVandDet.vand L z) (fun k m => φ (MA K N g hg A k m)) j m
      = L.mul (evq K L φ (z j) N A) (LibVandDet.vand L z j m) := by
  have hh := evq_hom K L φ hφ (z j) N g hg (hz j hj)
  have e1 : mmul (toSemi L) (N + 1) (LibVandDet.vand L z) (fun k m => φ (MA K N g hg A k m)) j m
      = evq K L φ (z j) N ((qR K N g hg).mul A (pw (qR K N g hg) (tt K N) m)) := by
    show sum (toSemi L) (fun k => L.mul (pw L (z j) k) (φ (MA K N g hg A k m))) (rng (N + 1)) = evS L φ (z j) _ (N + 1)
    rw [evS_sum L φ (z j)]
    apply sum_ext (toSemi L); intro k
    show L.mul (pw L (z j) k) (φ (MA K N g hg A k m)) = L.mul (φ (MA K N g hg A k m)) (pw L (z j) k)
    exact L.mul_comm _ _
  rw [e1, hh.2.2.2, LibFrobCyc.hom_pw (qR K N g hg) L _ hh, evq_t K L φ hφ N hN (z j)]
  rfl

include hφ hz in
/-- **det V · φ(N(A)) = (Π_j A(z_j))·det V.** -/
theorem det_vand_eval (hN : 1 ≤ N) (A : TP R N) :
    L.mul (det L (N + 1) (LibVandDet.vand L z)) (φ (normQ K N g hg A))
      = L.mul (pF L (fun j => evq K L φ (z j) N A) (N + 1)) (det L (N + 1) (LibVandDet.vand L z)) := by
  unfold normQ
  rw [LibNormHom.det_hom K L φ hφ (N + 1) (MA K N g hg A), ← LibDetMul.det_mul L (N + 1),
    det_ext L (N + 1) _ (fun j m => L.mul (evq K L φ (z j) N A) (LibVandDet.vand L z j m))
      (fun j m hj _ => vand_row K L φ hφ N g hg z hz hN A j m hj),
    det_rscale L (N + 1) (fun j => evq K L φ (z j) N A) (LibVandDet.vand L z)]

end Eval

end LibVandEval

#print axioms LibVandEval.det_rscale
#print axioms LibVandEval.evS_sum
#print axioms LibVandEval.evq_t
#print axioms LibVandEval.vand_row
#print axioms LibVandEval.det_vand_eval

/-
  lib/acc/AccFqCirc.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds): circuit seeds made of
  short seeds. A circuit seed σs has one t-tuple of field pairs per layer; toVec turns it into the vector seed list of
  AccTopMajC (layer (gs, k, n, t) gets vecsT n τ). With every layer working modulo the same prime p = k + 1, fan-ins at
  most W ≤ n and at most Gm gates per layer, and Nn = |els|^(2t) seeds per layer, the number of bad circuit seeds
  satisfies Nn · #bad ≤ G · (Gm · Fw^t) · Nn^G for G layers (circ_bad), and 2 G Gm Fw^t < Nn makes fewer than half of
  the Nn^G circuit seeds bad (circ_maj).
    toVec, LayOK             vector seeds of a short circuit seed; per-layer conditions
    circ_bad                 union bound over layers (badS of AccGoodMajor)
    circ_maj                 2 · Σ badS < Nn^G
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFqLayer

namespace LibAccFqCirc
open DetChain LibRing LibPoly LibDist LibAccSmallBias LibAccFqRounds LibAccFqOr LibAccFqGate LibAccUnion
  LibAccGatePolL LibAccLayerC LibAccTopMajC LibAccUnionL LibAccFqLayer LibAccGoodMajor LibAccMultilin

variable {R : Type} [DecidableEq R] (K : CRing R) (k E : Nat)

def hdT (σs : List (List (R × R))) : List (R × R) :=
  match σs with
  | [] => []
  | τ :: _ => τ

def tlT (σs : List (List (R × R))) : List (List (R × R)) :=
  match σs with
  | [] => []
  | _ :: σs => σs

/-- the vector seeds of a short circuit seed (one tuple per layer). -/
def toVec : GL → List (List (R × R)) → List (List (List Nat))
  | [], _ => []
  | (_, _, n, _) :: Gl, σs => vecsT K k E n (hdT σs) :: toVec Gl (tlT σs)

/-- every layer: prime k + 1, fan-ins at most W ≤ n, at most Gm gates. -/
def LayOK (W Gm : Nat) : GL → Prop
  | [] => True
  | (gs, k', n, _) :: Gl => k' = k ∧ W ≤ n ∧ gs.length ≤ Gm ∧ (∀ g, g ∈ gs → g.2.length ≤ W) ∧ LayOK W Gm Gl

section
variable (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero)

include hp hc hK h10 in
/-- **Union bound over layers.** -/
theorem circ_bad (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (v : List Bool) (W Gm Fw : Nat) (els : List R) (hd : Dist els) (t : Nat)
    (hFw : W * els.length + els.length * (k + 1) ^ e ≤ Fw + els.length) :
    ∀ Gl : GL, LayOK k W Gm Gl →
      sumS (fun _ => 1) (tupL (prodL els els) t) *
        sumS (fun σs => badS (lbs v Gl) (toVec K k (e + 1) Gl σs)) (tupL (tupL (prodL els els) t) Gl.length) ≤
      Gl.length * (Gm * Fw ^ t) * sumS (fun _ => 1) (tupL (prodL els els) t) ^ Gl.length
  | [], _ => by show _ * (0 + 0) ≤ 0 * _ * 1; rw [Nat.zero_add, Nat.mul_zero, Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | (gs, k1, n, t1) :: Gl, ⟨hk1, hWn, hGm, hW, hrest⟩ => by
    have ih := circ_bad k' hk e hF v W Gm Fw els hd t hFw Gl hrest
    have hN := len_tup (tupL (prodL els els) t) Gl.length
    have hlay := layer_short_bad K k hp hc hK h10 k' hk e hF (valsG v Gl) W n Fw hWn els hd t hFw gs hW
    have hlay' : sumS (fun τ => anyI (gbadL k1 (valsG v Gl) gs) (vecsT K k (e + 1) n τ)) (tupL (prodL els els) t) ≤
        gs.length * Fw ^ t := by rw [hk1]; exact hlay
    clear hlay
    generalize hn : sumS (fun _ => 1) (tupL (prodL els els) t) = N at ih hN ⊢
    show N * sumS (fun σs => badS (lbs v ((gs, k1, n, t1) :: Gl)) (toVec K k (e + 1) ((gs, k1, n, t1) :: Gl) σs))
      (bindL (fun a => mapL (fun τ => a :: τ) (tupL (tupL (prodL els els) t) Gl.length)) (tupL (prodL els els) t)) ≤
      (Gl.length + 1) * (Gm * Fw ^ t) * (N ^ Gl.length * N)
    rw [sumS_bind]
    have h1 : ∀ a, sumS (fun σs => badS (lbs v ((gs, k1, n, t1) :: Gl)) (toVec K k (e + 1) ((gs, k1, n, t1) :: Gl) σs))
        (mapL (fun τ => a :: τ) (tupL (tupL (prodL els els) t) Gl.length)) ≤
        anyI (gbadL k1 (valsG v Gl) gs) (vecsT K k (e + 1) n a) * N ^ Gl.length +
        sumS (fun σs => badS (lbs v Gl) (toVec K k (e + 1) Gl σs)) (tupL (tupL (prodL els els) t) Gl.length) := fun a => by
      rw [sumS_map]
      show sumS (fun τ => orN (anyI (gbadL k1 (valsG v Gl) gs) (vecsT K k (e + 1) n a))
        (badS (lbs v Gl) (toVec K k (e + 1) Gl τ))) (tupL (tupL (prodL els els) t) Gl.length) ≤ _
      refine Nat.le_trans (sumS_le_add _ (fun _ => anyI (gbadL k1 (valsG v Gl) gs) (vecsT K k (e + 1) n a)) _
        (fun τ => orN_le _ _) _) ?_
      rw [sumS_const, hN]
      exact Nat.add_le_add_right (Nat.le_of_eq (Nat.mul_comm _ _)) _
    have h2 := sumS_le h1 (tupL (prodL els els) t)
    rw [union_bound.sumS_le_add_eq, sumS_const, hn] at h2
    have hc' : sumS (fun a => anyI (gbadL k1 (valsG v Gl) gs) (vecsT K k (e + 1) n a) * N ^ Gl.length) (tupL (prodL els els) t) ≤
        (Gm * Fw ^ t) * N ^ Gl.length := by
      rw [sumS_mul (fun a => anyI (gbadL k1 (valsG v Gl) gs) (vecsT K k (e + 1) n a)) (N ^ Gl.length)]
      exact Nat.mul_le_mul_right _ (Nat.le_trans hlay' (Nat.mul_le_mul_right _ hGm))
    generalize sumS (fun σs => badS (lbs v Gl) (toVec K k (e + 1) Gl σs)) (tupL (tupL (prodL els els) t) Gl.length) = S at ih h2
    generalize sumS (fun a => sumS (fun σs => badS (lbs v ((gs, k1, n, t1) :: Gl)) (toVec K k (e + 1) ((gs, k1, n, t1) :: Gl) σs))
      (mapL (fun τ => a :: τ) (tupL (tupL (prodL els els) t) Gl.length))) (tupL (prodL els els) t) = T at h2 ⊢
    generalize sumS (fun a => anyI (gbadL k1 (valsG v Gl) gs) (vecsT K k (e + 1) n a) * N ^ Gl.length) (tupL (prodL els els) t) = U at h2 hc'
    generalize Gm * Fw ^ t = c at hc' ih ⊢
    generalize Gl.length = G at ih hc' ⊢
    have h3 : N * T ≤ N * U + N * (N * S) := by
      have := Nat.mul_le_mul_left N h2
      refine Nat.le_trans this (Nat.le_of_eq ?_); lib_nat
    refine Nat.le_trans h3 ?_
    have h4 : N * U ≤ c * (N ^ G * N) := by
      have := Nat.mul_le_mul_left N hc'
      refine Nat.le_trans this (Nat.le_of_eq ?_); generalize N ^ G = M; lib_nat
    have h5 : N * (N * S) ≤ G * c * (N ^ G * N) := by
      have := Nat.mul_le_mul_left N ih
      refine Nat.le_trans this (Nat.le_of_eq ?_); generalize N ^ G = M; lib_nat
    refine Nat.le_trans (Nat.add_le_add h4 h5) (Nat.le_of_eq ?_)
    generalize N ^ G * N = M; lib_nat

include hp hc hK h10 in
/-- **Fewer than half of the short circuit seeds are bad.** -/
theorem circ_maj (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (v : List Bool) (W Gm Fw : Nat) (els : List R) (hd : Dist els) (t : Nat)
    (hFw : W * els.length + els.length * (k + 1) ^ e ≤ Fw + els.length) (Gl : GL) (hL : LayOK k W Gm Gl)
    (h : 2 * Gl.length * (Gm * Fw ^ t) < sumS (fun _ => 1) (tupL (prodL els els) t)) :
    2 * sumS (fun σs => badS (lbs v Gl) (toVec K k (e + 1) Gl σs)) (tupL (tupL (prodL els els) t) Gl.length) <
      sumS (fun _ => 1) (tupL (prodL els els) t) ^ Gl.length := by
  have hu := circ_bad K k hp hc hK h10 k' hk e hF v W Gm Fw els hd t hFw Gl hL
  generalize sumS (fun _ => 1) (tupL (prodL els els) t) = N at hu h ⊢
  generalize sumS (fun σs => badS (lbs v Gl) (toVec K k (e + 1) Gl σs)) (tupL (tupL (prodL els els) t) Gl.length) = S at hu ⊢
  generalize Gm * Fw ^ t = c at hu h
  generalize Gl.length = G at hu h ⊢
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have hM : 0 < N ^ G := pow_pos' hN G
  cases Nat.lt_or_ge (2 * S) (N ^ G) with
  | inl hl => exact hl
  | inr hge =>
    exfalso
    have a1 : N * N ^ G ≤ N * (2 * S) := Nat.mul_le_mul_left N hge
    have a2 : N * (2 * S) ≤ 2 * (G * c * N ^ G) := by
      have := Nat.mul_le_mul_left 2 hu
      refine Nat.le_trans (Nat.le_of_eq ?_) this; lib_nat
    have a3 : 2 * (G * c * N ^ G) < N * N ^ G := by
      have := Nat.mul_lt_mul_of_pos_right h hM
      refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) this; generalize N ^ G = M; lib_nat
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans a1 a2) a3)

end

end LibAccFqCirc

#print axioms LibAccFqCirc.circ_bad
#print axioms LibAccFqCirc.circ_maj

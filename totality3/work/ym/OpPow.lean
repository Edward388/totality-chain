/-
  ym/OpPow — T45, CL1-b3 step 4b and CL3, route (1), step 13: a quadratic form of a symmetric kernel against the traces of its powers.
  B is a symmetric kernel on slices of S links, Φ(x, ω) a polynomial in a slice and r more links, a = ∬ Φ², and
  m2 Φ Ψ B = ∫∫∫ Φ(x, ω) B(z, x) Ψ(z, ω).
    m2_sy, m2_two   symmetry, and m2 Φ Φ (B∘B) = ∬ (B Φ)²
    m_sq            (m2 Φ Φ B)² ≤ a · m2 Φ Φ (B∘B)
    m_hs            (m2 Φ Φ B)² ≤ a² · tr (B∘B)
    pow_bd          **(m2 Φ Φ B)^(2^j) ≤ a^(2^j) · tr B^(2^j)** for j ≥ 1
    dom_sq, dom_tr  a kernel A with |A(x, y)| ≤ V(x, y) has |A^(2^j)| ≤ V^(2^j) pointwise and |tr A^(2^j)| ≤ tr V^(2^j)
    pow_dom         **(m2 Φ Φ A)^(2^j) ≤ a^(2^j) · tr V^(2^j) for such an A**, so A may have any sign
  The quadratic form is thus bounded by the traces at any period, with no eigenvalue, no row sums and no constant depending on S.
  Kernel level, at a fixed truncation.  Lean 4 core only, no axioms.
-/
import ym.GramCorr
import ym.Unroll
import ym.TimeDecay

namespace OpPow

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux Unroll
open RadMom (ab)
open TimeDecay (pw pw_nn)

theorem ecat (x y : Cf) : x ++ y = cat [x, y] := by
  show x ++ y = x ++ (y ++ [])
  rw [apnil]

theorem evm (F G : MP) (c : Cf) : evC SU2.N (mpMul F G) c = ratR.mul (evC SU2.N F c) (evC SU2.N G c) := evC_mul SU2 F G c

/-! ## segments of three blocks -/

section
variable (S r : Nat)

/-- the segments of z ++ (x ++ ω) -/
theorem seg3 (z x w : Cf) (hz : z.length = S) (hx : x.length = S) :
    (∀ e, e < S → gt (z ++ (x ++ w)) (0 + e) = gt z e) ∧ (∀ e, e < S → gt (z ++ (x ++ w)) (S + e) = gt x e) ∧ (∀ e, gt (z ++ (x ++ w)) (S + S + e) = gt w e) := by
  have g1 : ∀ e, gt (z ++ (x ++ w)) (S + e) = gt (x ++ w) e := fun e => by
    have q := gt_hi z (x ++ w) e
    rw [hz] at q
    exact q
  refine ⟨fun e he => ?_, fun e he => ?_, fun e => ?_⟩
  · rw [Nat.zero_add]
    exact gt_lo z (x ++ w) e (by rw [hz]; exact he)
  · exact (g1 e).trans (gt_lo x w e (by rw [hx]; exact he))
  · rw [Nat.add_assoc, g1]
    have q := gt_hi x w e
    rw [hx] at q
    exact q

theorem len3 (z x w : Cf) (hz : z.length = S) (hx : x.length = S) (hw : w.length = r) : (z ++ (x ++ w)).length = S + (S + r) := by
  rw [LinkSign.len_app, LinkSign.len_app, hz, hx, hw]

/-- B(z, x), Φ(z, ω) and Φ(x, ω) in the blocks z, x, ω -/
def rA (B : MP) : MP := rd (S + (S + r)) [(0, S), (S, S)] B
def rZ (Φ : MP) : MP := rd (S + (S + r)) [(0, S), (S + S, r)] Φ
def rX (Φ : MP) : MP := rd (S + (S + r)) [(S, S), (S + S, r)] Φ

variable (z x w : Cf) (hz : z.length = S) (hx : x.length = S) (hw : w.length = r)
include hz hx hw

theorem vA (B : MP) : evC SU2.N (rA S r B) (z ++ (x ++ w)) = evC SU2.N B (cat [z, x]) := by
  obtain ⟨g1, g2, _⟩ := seg3 S z x w hz hx
  exact rd_val B _ _ (len3 S r z x w hz hx hw) [(0, S), (S, S)] [z, x] ⟨hz, g1, hx, g2, trivial⟩

theorem vZ (Φ : MP) : evC SU2.N (rZ S r Φ) (z ++ (x ++ w)) = evC SU2.N Φ (z ++ w) := by
  obtain ⟨g1, _, g3⟩ := seg3 S z x w hz hx
  rw [ecat z w]
  exact rd_val Φ _ _ (len3 S r z x w hz hx hw) [(0, S), (S + S, r)] [z, w] ⟨hz, g1, hw, fun e _ => g3 e, trivial⟩

theorem vX (Φ : MP) : evC SU2.N (rX S r Φ) (z ++ (x ++ w)) = evC SU2.N Φ (x ++ w) := by
  obtain ⟨_, g2, g3⟩ := seg3 S z x w hz hx
  exact (rd_val Φ _ _ (len3 S r z x w hz hx hw) [(S, S), (S + S, r)] [x, w] ⟨hx, g2, hw, fun e _ => g3 e, trivial⟩).trans (congrArg (evC SU2.N Φ) (ecat x w).symm)

end

/-! ## the quadratic form -/

section
variable (S r : Nat)

/-- the function B Ψ -/
def Ap (B Ψ : MP) : MP := iL S (mpMul (rA S r B) (rZ S r Ψ))
/-- the form -/
def m2 (Φ Ψ B : MP) : Q := integN SU2 haarSU2 (S + (S + r)) (mpMul (rX S r Φ) (mpMul (rA S r B) (rZ S r Ψ)))
/-- ∬ Φ Ψ -/
def ip (Φ Ψ : MP) : Q := integN SU2 haarSU2 (S + r) (mpMul Φ Ψ)

theorem m2_ap (Φ Ψ B : MP) : m2 S r Φ Ψ B = ip S r Φ (Ap S r B Ψ) := by
  unfold m2 ip
  rw [int_iL (S + r) S]
  refine int_eq _ _ _ (fun c hc uc => ?_)
  obtain ⟨x, w, e, hx, hw, _, _⟩ := split S r c hc uc
  rw [e, iL_mul S _ _ (x ++ w) (evC SU2.N Φ (x ++ w)) (fun z hz _ => vX S r z x w hz hx hw Φ), evm]
  rfl

theorem ap_ext (B B' Ψ Ψ' : MP) (hB : VE S B B') (hΨ : ∀ c : Cf, c.length = S + r → UC c → evC SU2.N Ψ c = evC SU2.N Ψ' c) (x w : Cf) (hx : x.length = S) (hw : w.length = r)
    (ux : UC x) (uw : UC w) : evC SU2.N (Ap S r B Ψ) (x ++ w) = evC SU2.N (Ap S r B' Ψ') (x ++ w) := iL_ext S _ _ _ _ (fun z hz uz => by
  rw [evm, evm, vA S r z x w hz hx hw, vA S r z x w hz hx hw, vZ S r z x w hz hx hw, vZ S r z x w hz hx hw, hB z x hz hx uz ux,
    hΨ (z ++ w) ((LinkSign.len_app z w).trans (by rw [hz, hw])) (uc_app z w uz uw)])

/-- **the form is symmetric** -/
theorem m2_sy (Φ Ψ B : MP) (hB : Sy S B) : m2 S r Φ Ψ B = m2 S r Ψ Φ B := by
  unfold m2
  rw [int_iL (S + r) S, int_iL r S, int_iL (S + r) S, int_iL r S]
  refine int_eq _ _ _ (fun w hw _ => fub S _ _ w (fun u v hu hv uu uv => ?_))
  rw [evm, evm, evm, evm, vX S r u v w hu hv hw, vA S r u v w hu hv hw, vZ S r u v w hu hv hw, vX S r v u w hv hu hw, vA S r v u w hv hu hw, vZ S r v u w hv hu hw, hB u v hu hv uu uv]
  generalize evC SU2.N Φ (v ++ w) = a
  generalize evC SU2.N Ψ (u ++ w) = b
  generalize evC SU2.N B (cat [v, u]) = c
  lib_ring

/-- the function (B∘B) Φ is B (B Φ) -/
theorem ap_two (B Φ : MP) (x w : Cf) (hx : x.length = S) (hw : w.length = r) :
    evC SU2.N (Ap S r (cmp S B B) Φ) (x ++ w) = evC SU2.N (Ap S r B (Ap S r B Φ)) (x ++ w) := by
  have lx : (x ++ w).length = S + r := (LinkSign.len_app x w).trans (by rw [hx, hw])
  -- the integrand in u, v, x, w: the first argument of B is z
  let G : MP := mpMul (rd (S + (S + (S + r))) [(S, S), (S + S + S, r)] Φ) (mpMul (rd (S + (S + (S + r))) [(S, S), (0, S)] B) (rd (S + (S + (S + r))) [(0, S), (S + S, S)] B))
  let G' : MP := mpMul (rd (S + (S + (S + r))) [(S, S), (S + S, S)] B) (mpMul (rd (S + (S + (S + r))) [(0, S), (S, S)] B) (rd (S + (S + (S + r))) [(0, S), (S + S + S, r)] Φ))
  have sg : ∀ u v : Cf, u.length = S → v.length = S → (u ++ (v ++ (x ++ w))).length = S + (S + (S + r)) ∧ (∀ e, e < S → gt (u ++ (v ++ (x ++ w))) (0 + e) = gt u e) ∧
      (∀ e, e < S → gt (u ++ (v ++ (x ++ w))) (S + e) = gt v e) ∧ (∀ e, e < S → gt (u ++ (v ++ (x ++ w))) (S + S + e) = gt x e) ∧ (∀ e, gt (u ++ (v ++ (x ++ w))) (S + S + S + e) = gt w e) := fun u v hu hv => by
    obtain ⟨g1, g2, g3⟩ := seg3 S u v (x ++ w) hu hv
    refine ⟨len3 S (S + r) u v (x ++ w) hu hv lx, g1, g2, fun e he => (g3 e).trans (gt_lo x w e (by rw [hx]; exact he)), fun e => ?_⟩
    rw [Nat.add_assoc (S + S) S e, g3]
    have q := gt_hi x w e
    rw [hx] at q
    exact q
  have vG : ∀ u v : Cf, u.length = S → v.length = S → evC SU2.N G (u ++ (v ++ (x ++ w))) = ratR.mul (evC SU2.N Φ (v ++ w)) (ratR.mul (evC SU2.N B (cat [v, u])) (evC SU2.N B (cat [u, x]))) := fun u v hu hv => by
    obtain ⟨l, g1, g2, g3, g4⟩ := sg u v hu hv
    show evC SU2.N (mpMul _ (mpMul _ _)) _ = _
    rw [evm, evm, rd_val Φ _ _ l [(S, S), (S + S + S, r)] [v, w] ⟨hv, g2, hw, fun e _ => g4 e, trivial⟩, rd_val B _ _ l [(S, S), (0, S)] [v, u] ⟨hv, g2, hu, g1, trivial⟩,
      rd_val B _ _ l [(0, S), (S + S, S)] [u, x] ⟨hu, g1, hx, g3, trivial⟩, ← ecat v w]
  have vG' : ∀ u v : Cf, u.length = S → v.length = S → evC SU2.N G' (u ++ (v ++ (x ++ w))) = ratR.mul (evC SU2.N B (cat [v, x])) (ratR.mul (evC SU2.N B (cat [u, v])) (evC SU2.N Φ (u ++ w))) := fun u v hu hv => by
    obtain ⟨l, g1, g2, g3, g4⟩ := sg u v hu hv
    show evC SU2.N (mpMul _ (mpMul _ _)) _ = _
    rw [evm, evm, rd_val B _ _ l [(S, S), (S + S, S)] [v, x] ⟨hv, g2, hx, g3, trivial⟩, rd_val B _ _ l [(0, S), (S, S)] [u, v] ⟨hu, g1, hv, g2, trivial⟩,
      rd_val Φ _ _ l [(0, S), (S + S + S, r)] [u, w] ⟨hu, g1, hw, fun e _ => g4 e, trivial⟩, ← ecat u w]
  have h1 : evC SU2.N (Ap S r (cmp S B B) Φ) (x ++ w) = evC SU2.N (iL S (iL S G)) (x ++ w) := iL_ext S _ _ _ _ (fun z hz uz => by
    rw [evm, vA S r z x w hz hx hw, vZ S r z x w hz hx hw]
    have e : evC SU2.N (cmp S B B) (cat [z, x]) = evC SU2.N (iL S (mpMul (rd (S + (S + (S + r))) [(S, S), (0, S)] B) (rd (S + (S + (S + r))) [(0, S), (S + S, S)] B))) (z ++ (x ++ w)) :=
      iL_ext S _ _ _ _ (fun u hu uu => by
        obtain ⟨l, g1, g2, g3, _⟩ := sg u z hu hz
        rw [cmp_in S B B u z x hu hz hx, evm, rd_val B _ _ l [(S, S), (0, S)] [z, u] ⟨hz, g2, hu, g1, trivial⟩, rd_val B _ _ l [(0, S), (S + S, S)] [u, x] ⟨hu, g1, hx, g3, trivial⟩])
    rw [e]
    refine Eq.trans (ratR.mul_comm _ _) (iL_mul S (rd (S + (S + (S + r))) [(S, S), (S + S + S, r)] Φ) _ (z ++ (x ++ w)) (evC SU2.N Φ (z ++ w)) (fun u hu _ => ?_)).symm
    obtain ⟨l, _, g2, _, g4⟩ := sg u z hu hz
    rw [rd_val Φ _ _ l [(S, S), (S + S + S, r)] [z, w] ⟨hz, g2, hw, fun e _ => g4 e, trivial⟩, ← ecat z w])
  have h2 : evC SU2.N (Ap S r B (Ap S r B Φ)) (x ++ w) = evC SU2.N (iL S (iL S G')) (x ++ w) := iL_ext S _ _ _ _ (fun v hv uv => by
    rw [evm, vA S r v x w hv hx hw, vZ S r v x w hv hx hw]
    have e : evC SU2.N (Ap S r B Φ) (v ++ w) = evC SU2.N (iL S (mpMul (rd (S + (S + (S + r))) [(0, S), (S, S)] B) (rd (S + (S + (S + r))) [(0, S), (S + S + S, r)] Φ))) (v ++ (x ++ w)) :=
      iL_ext S _ _ _ _ (fun u hu uu => by
        obtain ⟨l, g1, g2, _, g4⟩ := sg u v hu hv
        rw [evm, vA S r u v w hu hv hw, vZ S r u v w hu hv hw, evm, rd_val B _ _ l [(0, S), (S, S)] [u, v] ⟨hu, g1, hv, g2, trivial⟩,
          rd_val Φ _ _ l [(0, S), (S + S + S, r)] [u, w] ⟨hu, g1, hw, fun e _ => g4 e, trivial⟩, ← ecat u w])
    rw [e]
    refine (iL_mul S (rd (S + (S + (S + r))) [(S, S), (S + S, S)] B) _ (v ++ (x ++ w)) (evC SU2.N B (cat [v, x])) (fun u hu _ => ?_)).symm
    obtain ⟨l, _, g2, g3, _⟩ := sg u v hu hv
    exact rd_val B _ _ l [(S, S), (S + S, S)] [v, x] ⟨hv, g2, hx, g3, trivial⟩)
  rw [h1, h2]
  refine fub S G G' (x ++ w) (fun u v hu hv _ _ => ?_)
  rw [vG u v hu hv, vG' v u hv hu]
  generalize evC SU2.N Φ (v ++ w) = a
  generalize evC SU2.N B (cat [v, u]) = b
  generalize evC SU2.N B (cat [u, x]) = c
  lib_ring

/-- **the form of the square** -/
theorem m2_two (Φ B : MP) (hB : Sy S B) : m2 S r Φ Φ (cmp S B B) = ip S r (Ap S r B Φ) (Ap S r B Φ) := by
  rw [← m2_ap S r (Ap S r B Φ) Φ B, m2_sy S r (Ap S r B Φ) Φ B hB, m2_ap, m2_ap]
  refine int_eq _ _ _ (fun c hc uc => ?_)
  obtain ⟨x, w, e, hx, hw, _, _⟩ := split S r c hc uc
  rw [evm, evm, e, ap_two S r B Φ x w hx hw]

/-- **the first step** -/
theorem m_sq (Φ B : MP) (hB : Sy S B) : ratO.le (ratR.mul (m2 S r Φ Φ B) (m2 S r Φ Φ B)) (ratR.mul (ip S r Φ Φ) (m2 S r Φ Φ (cmp S B B))) := by
  rw [m2_two S r Φ B hB, m2_ap]
  exact IntCS.int_cs (S + r) Φ (Ap S r B Φ)

/-- the square of B Φ against the trace -/
theorem ap_hs (Φ B : MP) (hB : Sy S B) : ratO.le (ip S r (Ap S r B Φ) (Ap S r B Φ)) (ratR.mul (tr S (cmp S B B)) (ip S r Φ Φ)) := by
  let F1 : MP := rd (S + r) [(0, S), (0, S)] (cmp S B B)
  let F2 : MP := rd (S + r) [(S, r)] (iL S (mpMul Φ Φ))
  have v1 : ∀ x w : Cf, x.length = S → w.length = r → evC SU2.N F1 (x ++ w) = evC SU2.N (cmp S B B) (cat [x, x]) := fun x w hx hw => by
    have g : ∀ e, e < S → gt (x ++ w) (0 + e) = gt x e := fun e he => by
      rw [Nat.zero_add]
      exact gt_lo x w e (by rw [hx]; exact he)
    exact rd_val _ _ _ ((LinkSign.len_app x w).trans (by rw [hx, hw])) [(0, S), (0, S)] [x, x] ⟨hx, g, hx, g, trivial⟩
  have v2 : ∀ x w : Cf, x.length = S → w.length = r → evC SU2.N F2 (x ++ w) = evC SU2.N (iL S (mpMul Φ Φ)) w := fun x w hx hw => by
    have g : ∀ e, e < r → gt (x ++ w) (S + e) = gt w e := fun e _ => by
      have q := gt_hi x w e
      rw [hx] at q
      exact q
    refine (rd_val _ _ _ ((LinkSign.len_app x w).trans (by rw [hx, hw])) [(S, r)] [w] ⟨hw, g, trivial⟩).trans ?_
    show evC SU2.N _ (w ++ []) = _
    rw [apnil]
  have h1 : ratO.le (ip S r (Ap S r B Φ) (Ap S r B Φ)) (integN SU2 haarSU2 (S + r) (mpMul F2 F1)) := int_mono _ _ _ (fun c hc uc => by
    obtain ⟨x, w, e, hx, hw, ux, uw⟩ := split S r c hc uc
    rw [evm, evm, e, v1 x w hx hw, v2 x w hx hw]
    let P1 : MP := fz S (x ++ w) (rA S r B)
    let P2 : MP := fz S (x ++ w) (rZ S r Φ)
    have p1 : ∀ z : Cf, z.length = S → evC SU2.N P1 z = evC SU2.N B (cat [z, x]) := fun z hz => (fz_val S (x ++ w) z _ hz).trans (vA S r z x w hz hx hw B)
    have p2 : ∀ z : Cf, z.length = S → evC SU2.N P2 z = evC SU2.N Φ (z ++ w) := fun z hz => (fz_val S (x ++ w) z _ hz).trans (vZ S r z x w hz hx hw Φ)
    have a : evC SU2.N (Ap S r B Φ) (x ++ w) = integN SU2 haarSU2 S (mpMul P1 P2) := (iL_fz S _ _).trans (int_eq S _ _ (fun z hz _ => by
      rw [fz_val S _ z _ hz, evm, evm, p1 z hz, p2 z hz, vA S r z x w hz hx hw, vZ S r z x w hz hx hw]))
    have b : evC SU2.N (cmp S B B) (cat [x, x]) = integN SU2 haarSU2 S (mpMul P1 P1) := (iL_fz S _ _).trans (int_eq S _ _ (fun z hz uz => by
      rw [fz_val S _ z _ hz, cmp_in S B B z x x hz hx hx, evm, p1 z hz, hB x z hx hz ux uz]))
    have d : evC SU2.N (iL S (mpMul Φ Φ)) w = integN SU2 haarSU2 S (mpMul P2 P2) := (iL_fz S _ _).trans (int_eq S _ _ (fun z hz _ => by
      rw [fz_val S _ z _ hz, evm, evm, p2 z hz]))
    rw [a, b, d]
    exact ratO.le_trans _ _ _ (IntCS.int_cs S P1 P2) (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)))
  refine ratO.le_trans _ _ _ h1 (R2aAbs.leq ratR ratO _ _ ?_)
  unfold ip
  rw [int_iL r S, int_iL r S]
  refine Eq.trans (int_eq r _ (mpMul (mpC (tr S (cmp S B B))) (iL S (mpMul Φ Φ))) (fun w hw uw => ?_)) (HaarGenE.integN_smul SU2 haarSU2 r _ _)
  rw [iL_mul S F2 F1 w _ (fun x hx _ => v2 x w hx hw), evm, show evC SU2.N (mpC (tr S (cmp S B B))) w = tr S (cmp S B B) from Open.YangMillsC.Lem.evP_C _ _]
  refine Eq.trans (ratR.mul_comm _ _) (congrArg (fun t => ratR.mul t (evC SU2.N (iL S (mpMul Φ Φ)) w)) ?_)
  rw [iL_fz]
  refine int_eq S _ _ (fun x hx _ => ?_)
  rw [fz_val S w x _ hx, v1 x w hx hw, pk1 S _ x hx]

/-- **the last step** -/
theorem m_hs (Φ B : MP) (hB : Sy S B) : ratO.le (ratR.mul (m2 S r Φ Φ B) (m2 S r Φ Φ B)) (ratR.mul (ratR.mul (ip S r Φ Φ) (ip S r Φ Φ)) (tr S (cmp S B B))) := by
  have a := m_sq S r Φ B hB
  rw [m2_two S r Φ B hB] at a
  refine ratO.le_trans _ _ _ a (ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (IntCS.int_sq _ Φ) (ap_hs S r Φ B hB)) (R2aAbs.leq ratR ratO _ _ ?_))
  show ratR.mul (ip S r Φ Φ) (ratR.mul (tr S (cmp S B B)) (ip S r Φ Φ)) = _
  generalize ip S r Φ Φ = u
  generalize tr S (cmp S B B) = v
  lib_ring

/-! ## all powers of two -/

/-- the power 2^j -/
def sqk : MP → Nat → MP
  | B, 0 => B
  | B, j + 1 => sqk (cmp S B B) j

theorem cmp_sy (B : MP) (hB : Sy S B) : Sy S (cmp S B B) := fun x y hx hy ux uy => cmp_tr S B B hB hB x y hx hy ux uy

theorem pw_sq (x : Q) : ∀ j, pw x (j + 1) = pw (ratR.mul x x) j
  | 0 => rfl
  | j + 1 => by
    show ratR.mul (pw x (j + 1)) (pw x (j + 1)) = ratR.mul (pw (ratR.mul x x) j) (pw (ratR.mul x x) j)
    rw [pw_sq x j]

theorem pw_mul (x y : Q) : ∀ j, pw (ratR.mul x y) j = ratR.mul (pw x j) (pw y j)
  | 0 => rfl
  | j + 1 => by
    show ratR.mul (pw (ratR.mul x y) j) (pw (ratR.mul x y) j) = ratR.mul (ratR.mul (pw x j) (pw x j)) (ratR.mul (pw y j) (pw y j))
    rw [pw_mul x y j]
    generalize pw x j = a
    generalize pw y j = b
    lib_ring

theorem pw_le (x y : Q) (hx : ratO.le ratR.zero x) (h : ratO.le x y) : ∀ j, ratO.le (pw x j) (pw y j)
  | 0 => h
  | j + 1 => ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (pw_nn x hx j) (pw_le x y hx h j)) (GramCorr.mr _ _ _ (pw_le x y hx h j) (pw_nn y (ratO.le_trans _ _ _ hx h) j))

/-- **the form against the trace of every power 2^(j+1)** -/
theorem pow_bd (Φ : MP) : ∀ (j : Nat) (B : MP), Sy S B → ratO.le (pw (m2 S r Φ Φ B) (j + 1)) (ratR.mul (pw (ip S r Φ Φ) (j + 1)) (tr S (sqk S B (j + 1))))
  | 0, B, hB => m_hs S r Φ B hB
  | j + 1, B, hB => by
    rw [pw_sq]
    refine ratO.le_trans _ _ _ (pw_le _ _ (SphPos.sq0 _) (m_sq S r Φ B hB) (j + 1)) ?_
    rw [pw_mul]
    refine ratO.le_trans _ _ _ (LimLe.le_mulr _ _ _ (pw_nn _ (IntCS.int_sq _ Φ) (j + 1)) (pow_bd Φ j (cmp S B B) (cmp_sy S B hB))) (R2aAbs.leq ratR ratO _ _ ?_)
    show ratR.mul (pw (ip S r Φ Φ) (j + 1)) (ratR.mul (pw (ip S r Φ Φ) (j + 1)) (tr S (sqk S (cmp S B B) (j + 1)))) = ratR.mul (ratR.mul (pw (ip S r Φ Φ) (j + 1)) (pw (ip S r Φ Φ) (j + 1))) (tr S (sqk S (cmp S B B) (j + 1)))
    generalize pw (ip S r Φ Φ) (j + 1) = a
    generalize tr S (sqk S (cmp S B B) (j + 1)) = b
    lib_ring

/-! ## domination -/

/-- |A(x, y)| ≤ V(x, y) at unit configurations -/
def Dom (A V : MP) : Prop := ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → ab ratR ratO (evC SU2.N A (cat [x, y])) (evC SU2.N V (cat [x, y]))

theorem int_dom (n : Nat) (F H : MP) (h : ∀ c : Cf, c.length = n → UC c → ab ratR ratO (evC SU2.N F c) (evC SU2.N H c)) : ab ratR ratO (integN SU2 haarSU2 n F) (integN SU2 haarSU2 n H) := by
  have e' : ratR.neg (integN SU2 haarSU2 n F) = integN SU2 haarSU2 n (mpScale (ratR.neg ratR.one) [] F) := by
    refine Eq.trans ?_ (HaarGenS.integN_scale SU2 haarSU2 n (ratR.neg ratR.one) F).symm
    show _ = ratR.mul (ratR.neg ratR.one) (integN SU2 haarSU2 n F)
    lib_ring
  constructor
  · exact int_mono n _ _ (fun c hc uc => (h c hc uc).1)
  · rw [e']
    refine int_mono n _ _ (fun c hc uc => ?_)
    rw [HaarGenE.evC_scale0 SU2]
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (h c hc uc).2
    show ratR.mul (ratR.neg ratR.one) (evC SU2.N F c) = _
    lib_ring

theorem dom_cmp (A V A' V' : MP) (h : Dom S A V) (h' : Dom S A' V') : Dom S (cmp S A A') (cmp S V V') := fun x y hx hy ux uy => by
  show ab ratR ratO (evC SU2.N (iL S _) _) (evC SU2.N (iL S _) _)
  rw [iL_fz, iL_fz]
  refine int_dom S _ _ (fun z hz uz => ?_)
  rw [fz_val S _ z _ hz, fz_val S _ z _ hz, cmp_in S A A' z x y hz hx hy, cmp_in S V V' z x y hz hx hy]
  exact HomPos.ab_mul2 _ _ _ _ (h x z hx hz ux uz) (h' z y hz hy uz uy)

theorem dom_sq : ∀ (j : Nat) (A V : MP), Dom S A V → Dom S (sqk S A j) (sqk S V j)
  | 0, _, _, h => h
  | j + 1, A, V, h => dom_sq j (cmp S A A) (cmp S V V) (dom_cmp S A V A V h h)

theorem dom_tr (A V : MP) (h : Dom S A V) : ab ratR ratO (tr S A) (tr S V) := int_dom S _ _ (fun x hx ux => by
  rw [pk1 S A x hx, pk1 S V x hx]
  exact h x x hx hx ux ux)

/-- **the form of a dominated kernel** -/
theorem pow_dom (Φ A V : MP) (hA : Sy S A) (h : Dom S A V) (j : Nat) : ratO.le (pw (m2 S r Φ Φ A) (j + 1)) (ratR.mul (pw (ip S r Φ Φ) (j + 1)) (tr S (sqk S V (j + 1)))) :=
  ratO.le_trans _ _ _ (pow_bd S r Φ j A hA) (LimLe.le_mulr _ _ _ (pw_nn _ (IntCS.int_sq _ Φ) (j + 1)) (dom_tr S _ _ (dom_sq S (j + 1) A V h)).1)

end

end OpPow

#print axioms OpPow.m2_sy
#print axioms OpPow.ap_two
#print axioms OpPow.m2_two
#print axioms OpPow.m_sq
#print axioms OpPow.m_hs
#print axioms OpPow.pow_bd
#print axioms OpPow.dom_sq
#print axioms OpPow.dom_tr
#print axioms OpPow.pow_dom

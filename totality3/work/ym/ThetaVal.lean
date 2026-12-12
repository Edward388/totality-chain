/-
  ym/ThetaVal — T45C-g7c step 8d: the values of the reflection maps.  The conjugation of block b built from the block
  reversal (StarBlk.starB) is the direct substitution of block b by the entries of its conjugate (stD), and a link
  exchange is the renaming substitution v ↦ sw v.  These substitution forms give the plane invariance and the
  upper-half dependence of θ b used in reflection positivity.
    isX_inB0     the first matrix is block 0
    rv_rv        the block reversal is an involution
    stD          U_b ↦ U_b* as a substitution (other variables fixed)
    starB_val    starB b F ≡ F[stD b]
    swap_val     swapP a b F ≡ F[v ↦ sw v]
    subst_comp   F[t][s] ≡ F[v ↦ (t v)[s]]
  Lean 4 core only, no axioms.
-/
import ym.StarBlk
import ym.SwapBlk
import ym.BlkDep

namespace ThetaVal

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP HaarGenJ RevBlock StarB0 StarBlk SwapBlk

theorem isX_inB0 (N u : Nat) : isX N u = inB (2 * N * N) 0 u := by
  show Nat.blt u (2 * N * N) = (Nat.ble (0 * (2 * N * N)) u && Nat.blt u ((0 + 1) * (2 * N * N)))
  rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  rfl

theorem rv_rv (B n v : Nat) : rv B n (rv B n v) = v := by
  cases B with
  | zero =>
    have e : ∀ w, rv 0 n w = w := fun w => rvA_out 0 n 0 w (Nat.zero_le _)
    rw [e, e]
  | succ B' =>
    obtain ⟨c, r, hr, ev⟩ := VarDec.dm_ex (B' + 1) (Nat.succ_pos B') v
    subst ev
    cases Nat.lt_or_ge c n with
    | inl hc =>
      rw [show rv (B' + 1) n (c * (B' + 1) + r) = (n - (c + 1)) * (B' + 1) + r from rvA_in _ n 0 c r hc hr,
        show rv (B' + 1) n ((n - (c + 1)) * (B' + 1) + r) = (n - ((n - (c + 1)) + 1)) * (B' + 1) + r from
          rvA_in _ n 0 _ r (sub_lt_n n c hc) hr,
        refl_half n (n - (c + 1)) c hc rfl]
    | inr hc =>
      have hv : n * (B' + 1) ≤ c * (B' + 1) + r := Nat.le_trans (mul_le_r _ hc) (Nat.le_add_right _ _)
      have e : rv (B' + 1) n (c * (B' + 1) + r) = c * (B' + 1) + r := rvA_out _ n 0 _ hv
      rw [e, e]

/-- U_b ↦ U_b* on the block b, other variables fixed -/
def stD (N b w : Nat) : MP :=
  cond (inB (2 * N * N) b w) (shiftUp (b * (2 * N * N)) (sMat N (cmStar (cmVar N 0)) (w - b * (2 * N * N)))) (mpV w)

theorem only_lt (N : Nat) (F : MP) (hF : OnlyX N F) : ∀ t, t ∈ F → ∀ u, u ∈ t.2 → u < 2 * N * N :=
  fun t ht u hu => Nat.le_of_ble_eq_true (hF t ht u hu)

/-- the variables of block 0 go to block b under the reversal of the first b + 1 blocks -/
theorem rv_low (N b u : Nat) (hu : u < 2 * N * N) : rv (2 * N * N) (b + 1) u = u + b * (2 * N * N) := by
  have p := rv_pt (2 * N * N) (b + 1) b (Nat.lt_succ_self b) u
  have h0 : inB (2 * N * N) ((b + 1) - (b + 1)) u = true := by
    rw [sss b b, Nat.sub_self, ← isX_inB0]; exact HaarSwap.blt_t hu
  have e1 : rv (2 * N * N) (b + 1) u - b * (2 * N * N) = u := by
    rw [p.2 h0, sss b b, Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
  have hin : inB (2 * N * N) b (rv (2 * N * N) (b + 1) u) = true := by rw [p.1]; exact h0
  have hle : b * (2 * N * N) ≤ rv (2 * N * N) (b + 1) u := by
    have hb : Nat.ble (b * (2 * N * N)) (rv (2 * N * N) (b + 1) u) = true := by
      cases e : Nat.ble (b * (2 * N * N)) (rv (2 * N * N) (b + 1) u) with
      | true => rfl
      | false =>
        have hin' : (Nat.ble (b * (2 * N * N)) (rv (2 * N * N) (b + 1) u) &&
          Nat.blt (rv (2 * N * N) (b + 1) u) ((b + 1) * (2 * N * N))) = true := hin
        rw [e] at hin'; exact hin'
    exact Nat.le_of_ble_eq_true hb
  rw [← LibNatSub.sub_add hle, e1]

/-- **the conjugation of block b through the reversal is the direct substitution** -/
theorem starB_val (N b : Nat) (F : MP) : PEq (starB N b F) (subst (stD N b) F) := fun ρ => by
  unfold starB
  rw [ev_revP ρ (2 * N * N) (b + 1), evP_subst (fun v => ρ (rv (2 * N * N) (b + 1) v)) (star0 N), ev_revP,
    evP_subst ρ (stD N b) F]
  refine evP_congr _ _ (fun w => ?_) F
  show evP (fun v => ρ (rv (2 * N * N) (b + 1) v)) (star0 N (rv (2 * N * N) (b + 1) w)) = evP ρ (stD N b w)
  have hx : isX N (rv (2 * N * N) (b + 1) w) = inB (2 * N * N) b w := by
    rw [isX_inB0, (rv_pt (2 * N * N) (b + 1) 0 (Nat.succ_pos b) w).1, sss b 0, Nat.sub_zero]
  cases e : inB (2 * N * N) b w with
  | false =>
    have hx' : isX N (rv (2 * N * N) (b + 1) w) = false := hx.trans e
    show evP _ (cond (isX N (rv (2 * N * N) (b + 1) w)) _ _) = evP ρ (cond (inB (2 * N * N) b w) _ _)
    rw [hx', e]
    show evP _ (mpV (rv (2 * N * N) (b + 1) w)) = evP ρ (mpV w)
    rw [evP_V, evP_V, rv_rv]
  | true =>
    have hx' : isX N (rv (2 * N * N) (b + 1) w) = true := hx.trans e
    have q := (rv_pt (2 * N * N) (b + 1) 0 (Nat.succ_pos b) w).2 (by rw [sss b 0]; exact e)
    rw [sss b 0, Nat.sub_zero, Nat.zero_mul, Nat.sub_zero] at q
    show evP _ (cond (isX N (rv (2 * N * N) (b + 1) w)) _ _) = evP ρ (cond (inB (2 * N * N) b w) _ _)
    rw [hx', e]
    show evP (fun v => ρ (rv (2 * N * N) (b + 1) v)) (sMat N (cmStar (cmVar N 0)) (rv (2 * N * N) (b + 1) w)) =
      evP ρ (shiftUp (b * (2 * N * N)) (sMat N (cmStar (cmVar N 0)) (w - b * (2 * N * N))))
    rw [q, evP_up]
    exact BlkDep.evP_on _ _ _ (fun t ht u hu => by rw [rv_low N b u (only_lt N _ (only_sm N _) t ht u hu)])

/-- **a link exchange is a renaming substitution** -/
theorem swap_val (B a b : Nat) (F : MP) : PEq (swapP B a b F) (subst (fun v => mpV (sw B a b v)) F) := fun ρ => by
  rw [ev_swapP, evP_subst]
  exact evP_congr _ _ (fun v => (evP_V ρ (sw B a b v)).symm) F

/-- **composition of substitutions** -/
theorem subst_comp (s t : Nat → MP) (F : MP) : PEq (subst s (subst t F)) (subst (fun v => subst s (t v)) F) := fun ρ => by
  rw [evP_subst, evP_subst, evP_subst]
  exact evP_congr _ _ (fun w => (evP_subst ρ s (t w)).symm) F

/-- substitution respects polynomial identity -/
theorem subst_peq (s : Nat → MP) (F F' : MP) (e : PEq F F') : PEq (subst s F) (subst s F') := fun ρ => by
  rw [evP_subst, evP_subst]; exact e _

end ThetaVal

#print axioms ThetaVal.isX_inB0
#print axioms ThetaVal.rv_rv
#print axioms ThetaVal.rv_low
#print axioms ThetaVal.starB_val
#print axioms ThetaVal.swap_val
#print axioms ThetaVal.subst_comp
#print axioms ThetaVal.subst_peq

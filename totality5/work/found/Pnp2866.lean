/-
  T330 piece 2866. found/Pnp2866 -- H67 path (i), piece K6f-24g: monotonicity of the gap lower bound.
  A lower bound for a smaller yes-set is stronger (nnlp_yes: a decider for the larger yes-set also decides the
  smaller one), and yesG k grows with k (yesG_mono: lg^k <= lg^k' for k <= k' when lg >= 1, and yesG is empty at
  lg = 0 for k >= 1). So LBgap k gives LBgap k' for every k' >= k (lb_mono), and the existential form
  (exists k, LBgap k) gives O0 (lb_ex_o0): the weakest single statement of path (i).
    * nnlp_yes, pw_mono_base1, yesG_mono, lb_mono, lb_ex_o0.
  CIC dependence: none.
-/
import found.Pnp2864
namespace Found.Pnp2866
set_option autoImplicit false
open Found.Pnp2507 (lg)
open Found.Pnp2855 (NEx)
open Found.Pnp2514 (NoNearLinP yesG)
open Found.Pnp2864 (LBgap)

theorem nnlp_yes (Y Y' No : List Bool -> Prop) (hsub : forall x, Y' x -> Y x) (h : NoNearLinP Y' No) : NoNearLinP Y No :=
  fun c hs => h c (fun N => by
    obtain ⟨C, o, hsz, hD⟩ := hs N
    exact ⟨C, o, hsz, fun x hx => ⟨fun hy => (hD x hx).1 (hsub x hy), (hD x hx).2⟩⟩)

theorem pw_mono_base1 (b : Nat) (hb : 1 ≤ b) (k k' : Nat) (h : k ≤ k') : b ^ k ≤ b ^ k' := Nat.pow_le_pow_right hb h

/-- yesG (k+1) is contained in yesG (k'+1) for k <= k'. -/
theorem yesG_mono (k k' : Nat) (h : k ≤ k') (T : List Bool) (hy : yesG (k + 1) T) : yesG (k' + 1) T := by
  obtain ⟨hT, C, o, hc, hwf, ho, htab⟩ := hy
  refine ⟨hT, C, o, ?_, hwf, ho, htab⟩
  cases e : lg T.length with
  | zero =>
    rw [e] at hc ho
    have hc0 : C.length ≤ 0 := hc
    have e0 : C.length = 0 := Nat.le_antisymm hc0 (Nat.zero_le _)
    rw [e0] at ho
    exact absurd ho (Nat.not_lt_zero o)
  | succ m =>
    rw [e] at hc
    exact Nat.le_trans hc (pw_mono_base1 (m + 1) (Nat.succ_pos m) (k + 1) (k' + 1) (Nat.succ_le_succ h))

/-- **LBgap k gives LBgap k' for k' >= k.** -/
theorem lb_mono (k k' : Nat) (h : k ≤ k') (hl : LBgap k) : LBgap k' :=
  fun K => nnlp_yes _ _ _ (yesG_mono k k' h) (hl K)

/-- **Path (i), weakest form: some k with LBgap k gives P != NP.** -/
theorem lb_ex_o0 (h : Exists fun k => LBgap k) : Found.Pnp2329.O0 :=
  match h with
  | ⟨k, hk⟩ => Found.Pnp2864.lb_o0 k hk

end Found.Pnp2866

#print axioms Found.Pnp2866.nnlp_yes
#print axioms Found.Pnp2866.pw_mono_base1
#print axioms Found.Pnp2866.yesG_mono
#print axioms Found.Pnp2866.lb_mono
#print axioms Found.Pnp2866.lb_ex_o0

/-
  T330 piece 3221. found/Pnp3221 -- H67 route (i), MagU piece MU3c-28b-6r15c-1: the point codes of a loop state. The bit
  code of a Boolean list a has length at most 18|a| + 2 (bl_le). In a state with SShP the round context is
  enc (cV (vc (CT TP) y0)) cR for a stored count-and-points value y0 (c0_shP), so the point of candidate y' is y' :: y0.2
  (ptL_cons, Pnp3210) and its code has length at most 2(18|y'| + 2) + 2 + |s| (pt_code_shP). With a bound Y on the candidates'
  lengths this is the point bound that hpb_shP (Pnp3219) asks for.
    * cvB_le, bl_le, c0_shP, pt_code_shP.
  CIC dependence: none.
-/
import found.Pnp3219
import found.Pnp3049
namespace Found.Pnp3221
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3028 (CT)
open Found.Pnp3049 (cons_len)
open Found.Pnp3076 (decC decC_ok)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3080 (InvL)
open Found.Pnp3108 (ptL)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)

theorem cvB_le : forall b : Bool, (cV (vc .bool b)).length <= 8
  | false => Nat.le_of_ble_eq_true rfl
  | true => Nat.le_of_ble_eq_true rfl

theorem e18 (c n : Nat) (h : c + c + 2 <= 18) : c + c + 2 + (18 * n + 2) <= 18 * (n + 1) + 2 := by
  have e : 18 + (18 * n + 2) = 18 * (n + 1) + 2 := by lib_nat
  rw [← e]; exact Nat.add_le_add_right h _

/-- **the code of a Boolean list is linear in its length.** -/
theorem bl_le : forall a : List Bool, (cV (vc (.list .bool) a)).length <= 18 * a.length + 2
  | [] => Nat.le_of_ble_eq_true rfl
  | b :: a => by
    show (cV (.cons (vc .bool b) (vc (.list .bool) a))).length <= 18 * (a.length + 1) + 2
    rw [cons_len]
    exact Nat.le_trans (Nat.add_le_add_left (bl_le a) _)
      (e18 _ a.length (Nat.add_le_add_right (Nat.add_le_add (cvB_le b) (cvB_le b)) 2))

/-- **the round context of a state with SShP stores a count-and-points value.** -/
theorem c0_shP (s : List Bool) (h : SShP s) :
    Exists fun y0 : Ty.D (CT TP) => Exists fun cR : List Bool => c0S s = enc (cV (vc (CT TP) y0)) cR :=
  match Found.Pnp3217.invL_shP s h with
  | ⟨_, _, _, cR, ⟨y0, hs, _⟩⟩ => ⟨y0, cR, by rw [hs]; exact Found.Pnp3078.c0S_val _ _ _⟩

/-- **the point code of a candidate in a state with SShP.** -/
theorem pt_code_shP (s : List Bool) (h : SShP s) (y : List Bool) :
    (cV (vc TP (ptL (P := .list .bool) (fun z => z) (enc (c0S s) y)))).length <=
      (18 * y.length + 2) + (18 * y.length + 2) + 2 + s.length :=
  match c0_shP s h with
  | ⟨y0, cR, hc⟩ => by
    rw [hc, Found.Pnp3210.ptL_cons]
    show (cV (.cons (vc (.list .bool) y) (vc TP y0.2))).length <= _
    rw [cons_len]
    have h2 : (cV (vc TP y0.2)).length <= s.length := by
      have h1 : (cV (vc TP y0.2)).length <= (cV (vc (CT TP) y0)).length := by
        show _ <= (cV (.cons (vc .nat y0.1) (vc TP y0.2))).length
        rw [cons_len]; exact Nat.le_add_left _ _
      have h3 : (cV (vc (CT TP) y0)).length <= (c0S s).length := by
        rw [hc, Found.Owf140.enc_len]
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ _))
      exact Nat.le_trans h1 (Nat.le_trans h3 (Nat.le_trans (Found.Pnp2182.len_sET _) (Found.Pnp2186.len_fET _)))
    exact Nat.le_trans (Nat.add_le_add_left h2 _) (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (bl_le y) (bl_le y)) 2) _)

end Found.Pnp3221

#print axioms Found.Pnp3221.cvB_le
#print axioms Found.Pnp3221.e18
#print axioms Found.Pnp3221.bl_le
#print axioms Found.Pnp3221.c0_shP
#print axioms Found.Pnp3221.pt_code_shP

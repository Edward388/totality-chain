/-
  T330 piece 3049. found/Pnp3049 -- H67 route (i), MagU piece MU2d: the candidate conditions CQ and LenOk from one code
  bound. A pair code has length 2|a| + 2 + |b| (cons_len), so it grows with each part (cons_mono2). A bit list of length k
  has a code of length at least 6k + 2 (bl_len), and a count is at most the list length (cntL_le), so the numeral of the
  count has a code no longer than the bit list (cnt_code); hence the counted list mapC u has a code no longer than u
  (mapC_code). Every answer list inside u has a code at most that of u (mem_code). So a code bound W on the candidate
  list gives CQ W (cq_of_code), and answer lists of length at most M give LenOk M (lenOk_of).
    * cons_len, cons_mono2, bl_len, cnt_code, mapC_code, mem_code, cq_of_code, lenOk_of.
  CIC dependence: none.
-/
import found.Pnp3045
namespace Found.Pnp3049
set_option autoImplicit false
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Owf140 (enc_len)
open Found.Pnp2999 (nil_len eN cvN_len)
open Found.Pnp3028 (CT)
open Found.Pnp3030 (cntL mapC)
open Found.Pnp3039 (cntL_le)
open Found.Pnp3041 (CQ cons_l cons_r)
open Found.Pnp3045 (LenOk)

theorem cons_len (a b : V) : (cV (.cons a b)).length = (cV a).length + (cV a).length + 2 + (cV b).length := by
  show (Found.Pnp4.enc (cV a) (cV b)).length = _
  rw [enc_len]

theorem cons_mono2 (a a' b b' : V) (h1 : (cV a).length <= (cV a').length) (h2 : (cV b).length <= (cV b').length) :
    (cV (.cons a b)).length <= (cV (.cons a' b')).length := by
  rw [cons_len, cons_len]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h1 h1) 2) h2

theorem cvB_ge (b : Bool) : 2 <= (cV (vc .bool b)).length := by
  cases b with
  | false => exact Nat.le_of_eq nil_len.symm
  | true =>
    show 2 <= (cV (.cons .nil .nil)).length
    rw [cons_len, nil_len]
    exact Nat.le_of_ble_eq_true rfl

theorem bl_len : forall a : List Bool, 6 * a.length + 2 <= (cV (vc (.list .bool) a)).length
  | [] => Nat.le_of_eq nil_len.symm
  | b :: a => by
    show 6 * (a.length + 1) + 2 <= (cV (.cons (vc .bool b) (vc (.list .bool) a))).length
    rw [cons_len, (eN a.length).symm]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (cvB_ge b) (cvB_ge b)) 2) (bl_len a)

theorem cnt_code (a : List Bool) : (cV (vc .nat (cntL a))).length <= (cV (vc (.list .bool) a)).length := by
  show (cV (vcN (cntL a))).length <= _
  rw [cvN_len]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (cntL_le a)) 2) (bl_len a)

variable {T : Ty}

theorem mapC_code : forall u : List (List Bool × Ty.D T),
    (cV (vc (.list (CT T)) (mapC u))).length <= (cV (vc (.list (.prod (.list .bool) T)) u)).length
  | [] => Nat.le_refl _
  | (a, _) :: u =>
    cons_mono2 _ _ _ _ (cons_mono2 _ _ _ _ (cnt_code a) (Nat.le_refl _)) (mapC_code u)

theorem mem_code : forall (u : List (List Bool × Ty.D T)) (p : List Bool × Ty.D T), List.Mem p u ->
    (cV (vc (.list .bool) p.1)).length <= (cV (vc (.list (.prod (.list .bool) T)) u)).length
  | _ :: _, _, .head _ => Nat.le_trans (cons_l _ _) (cons_l _ _)
  | _ :: u, p, .tail _ h => Nat.le_trans (mem_code u p h) (cons_r _ _)

/-- **one code bound gives the candidate condition.** -/
theorem cq_of_code (W : Nat) (u : List (List Bool × Ty.D T))
    (h : (cV (vc (.list (.prod (.list .bool) T)) u)).length <= W) : CQ W u :=
  ⟨h, Nat.le_trans (mapC_code u) h, fun p hp => Nat.le_trans (bl_len p.1) (Nat.le_trans (mem_code u p hp) h)⟩

theorem lenOk_of (M : Nat) : forall u : List (List Bool × Ty.D T),
    (forall p, List.Mem p u -> p.1.length <= M) -> LenOk M u
  | [], _ => True.intro
  | p :: u, h => ⟨h p (.head _), lenOk_of M u (fun q hq => h q (.tail _ hq))⟩

end Found.Pnp3049

#print axioms Found.Pnp3049.cons_len
#print axioms Found.Pnp3049.cons_mono2
#print axioms Found.Pnp3049.cvB_ge
#print axioms Found.Pnp3049.bl_len
#print axioms Found.Pnp3049.cnt_code
#print axioms Found.Pnp3049.mapC_code
#print axioms Found.Pnp3049.mem_code
#print axioms Found.Pnp3049.cq_of_code
#print axioms Found.Pnp3049.lenOk_of

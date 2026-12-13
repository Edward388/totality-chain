/-
  T330 piece 1139. found/Pnp1139 -- clearing the four work registers left by the pc stage
  (route (a)-2, PNP_MAP note 91 (ii): after the pc stage UPre (Pnp933) already makes the work
  registers 3, 7, 8, 11, 12, 14, 20-24 empty; four clears at o, o + 1, o + 2, o + 3 empty the other
  four, 9, 10, 15, 16, so the register stage starts with every work register empty and its work
  register bound S0 need not cover the start lengths M; the clears cost at most 4 (L + 1)).

  cl4, Cl4At; clr4_spec.
    * cl4, Cl4At; clr4_spec.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1138

namespace Found.Pnp1139

open Found.Pnp774 (IIns)
open Found.Pnp810 (trs)
open Found.Pnp849 (nthN)
open Found.Pnp930 (clL)
open Found.Pnp933 (UPre)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1092 (UPreL)
open Found.Pnp880 (ClrsAt)

def cl4 (m : Nat) : Nat := nthN [9, 10, 15, 16] m

structure Cl4At (q : List IIns) (o : Nat) : Prop where
  cl : ClrsAt q o cl4 4

theorem clr4_spec (xs : List (List Bool)) (q : List IIns) (o Bad : Nat) (h : Cl4At q o) (w T K L S Sx : Nat)
    (hL : L <= Sx) :
    StageSpecB xs q o (o + 4) Bad
      (fun x => (UPre w T 0 x /\ x 25 = trs K) /\ forall r, (x r).length <= L)
      (fun y => UPreL S w T Sx 0 y /\ y 25 = trs K) True (4 * (L + 1)) := by
  refine ⟨fun x hx _ => ?_, fun _ _ hn => absurd True.intro hn⟩
  obtain ⟨N, y, b, R, cz, k⟩ := Found.Pnp1014.clrL_runB xs q o L [9, 10, 15, 16] h.cl rfl x (fun m _ => hx.2 _)
  obtain ⟨⟨u1, u2, u3, u4, u5, u7, u8, u11, u12, u14, uz, u13, u19, u0⟩, h25⟩ := hx.1
  have kk : forall r, Nat.beq r 9 = false -> Nat.beq r 10 = false -> Nat.beq r 15 = false -> Nat.beq r 16 = false ->
      y r = x r := fun r a b c d => k r ⟨a, b, c, d, True.intro⟩
  have e9 : y 9 = [] := cz 0 (Nat.le_of_ble_eq_true rfl)
  have e10 : y 10 = [] := cz 1 (Nat.le_of_ble_eq_true rfl)
  have e15 : y 15 = [] := cz 2 (Nat.le_of_ble_eq_true rfl)
  have e16 : y 16 = [] := cz 3 (Nat.le_of_ble_eq_true rfl)
  have y3 : y 3 = [] := (kk 3 rfl rfl rfl rfl).trans u3
  have y7 : y 7 = [] := (kk 7 rfl rfl rfl rfl).trans u7
  have y8 : y 8 = [] := (kk 8 rfl rfl rfl rfl).trans u8
  have y11 : y 11 = [] := (kk 11 rfl rfl rfl rfl).trans u11
  have y12 : y 12 = [] := (kk 12 rfl rfl rfl rfl).trans u12
  have y14 : y 14 = [] := (kk 14 rfl rfl rfl rfl).trans u14
  have yz : forall m, m < 5 -> y (Found.Pnp927.cs20 m) = [] := fun m hm => by
    have av := Found.Pnp927.avoid_cs m [9, 10, 15, 16] (fun r hr => by
      cases hr with
      | head => exact Nat.le_of_ble_eq_true rfl
      | tail _ hr => cases hr with
        | head => exact Nat.le_of_ble_eq_true rfl
        | tail _ hr => cases hr with
          | head => exact Nat.le_of_ble_eq_true rfl
          | tail _ hr => cases hr with
            | head => exact Nat.le_of_ble_eq_true rfl
            | tail _ hr => cases hr)
    rw [k _ av]
    exact uz m hm
  refine ⟨N, y, Nat.le_trans b (Nat.le_refl _), R, ⟨⟨⟨(kk 1 rfl rfl rfl rfl).trans u1, (kk 2 rfl rfl rfl rfl).trans u2, y3,
    (kk 4 rfl rfl rfl rfl).trans u4, (kk 5 rfl rfl rfl rfl).trans u5, y7, y8, y11, y12, y14, yz,
    (kk 13 rfl rfl rfl rfl).trans u13, (kk 19 rfl rfl rfl rfl).trans u19, (kk 0 rfl rfl rfl rfl).trans u0⟩, ?_,
    by rw [kk 6 rfl rfl rfl rfl]; exact Nat.le_trans (hx.2 6) hL,
    by rw [kk 17 rfl rfl rfl rfl]; exact Nat.le_trans (hx.2 17) hL,
    by rw [kk 18 rfl rfl rfl rfl]; exact Nat.le_trans (hx.2 18) hL⟩, (kk 25 rfl rfl rfl rfl).trans h25⟩⟩
  intro mm hm
  cases mm with
  | zero =>
    show (y 3).length <= S
    rw [y3]; exact Nat.zero_le _
  | succ m => cases m with
    | zero =>
      show (y 7).length <= S
      rw [y7]; exact Nat.zero_le _
    | succ m => cases m with
      | zero =>
        show (y 8).length <= S
        rw [y8]; exact Nat.zero_le _
      | succ m => cases m with
        | zero =>
          show (y 9).length <= S
          rw [e9]; exact Nat.zero_le _
        | succ m => cases m with
          | zero =>
            show (y 10).length <= S
            rw [e10]; exact Nat.zero_le _
          | succ m => cases m with
            | zero =>
              show (y 11).length <= S
              rw [y11]; exact Nat.zero_le _
            | succ m => cases m with
              | zero =>
                show (y 12).length <= S
                rw [y12]; exact Nat.zero_le _
              | succ m => cases m with
                | zero =>
                  show (y 14).length <= S
                  rw [y14]; exact Nat.zero_le _
                | succ m => cases m with
                  | zero =>
                    show (y 15).length <= S
                    rw [e15]; exact Nat.zero_le _
                  | succ m => cases m with
                    | zero =>
                      show (y 16).length <= S
                      rw [e16]; exact Nat.zero_le _
                    | succ m => cases m with
                      | zero =>
                        show (y 20).length <= S
                        rw [show y 20 = [] from yz 0 (Nat.le_of_ble_eq_true rfl)]; exact Nat.zero_le _
                      | succ m => cases m with
                        | zero =>
                          show (y 21).length <= S
                          rw [show y 21 = [] from yz 1 (Nat.le_of_ble_eq_true rfl)]; exact Nat.zero_le _
                        | succ m => cases m with
                          | zero =>
                            show (y 22).length <= S
                            rw [show y 22 = [] from yz 2 (Nat.le_of_ble_eq_true rfl)]; exact Nat.zero_le _
                          | succ m => cases m with
                            | zero =>
                              show (y 23).length <= S
                              rw [show y 23 = [] from yz 3 (Nat.le_of_ble_eq_true rfl)]; exact Nat.zero_le _
                            | succ m => cases m with
                              | zero =>
                                show (y 24).length <= S
                                rw [show y 24 = [] from yz 4 (Nat.le_of_ble_eq_true rfl)]; exact Nat.zero_le _
                              | succ m => cases m with
                                | zero => exact absurd hm (Nat.lt_irrefl 15)
                                | succ m => exact absurd hm (fun hh => Nat.lt_irrefl 15 (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ 15) (Nat.le_add_left 16 m)) hh))

end Found.Pnp1139

#print axioms Found.Pnp1139.clr4_spec

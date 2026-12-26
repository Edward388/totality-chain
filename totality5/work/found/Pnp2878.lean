/-
  T330 piece 2878. found/Pnp2878 -- cell 3, step C2b-3e-3: writing a word back with its end mark.
  wencP s u writes the end mark onto u and then pops the raw bits of s, pushing each as a token pair, so that u
  receives encW of the bits in the reverse of the popping order: with s holding q, u becomes encW (revApp q []) ++ u
  (wenc_run, 4 |q| + 3 steps, exit 9). Together with Pnp2876 (moving a word reverses it) a word read out and written
  back keeps its order.
    * wencP, wloop, wenc_run.
  CIC dependence: none.
-/
import found.Pnp2876
namespace Found.Pnp2878
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp2869 (run1_pop1 run1_pop0 run1_popE run1_push run1_jmp ne_sym)
open Found.Pnp2876 (encW)

def wencP (s u : Nat) : List Ins :=
  [.push u false, .push u false, .pop s 9 3 6, .push u false, .push u true, .jmp 2, .push u true, .push u true, .jmp 2]

theorem wloop (s u : Nat) (hsu : Nat.beq s u = false) : forall (q p v : List Bool) (x : Nat -> List Bool),
    x s = q -> x u = encW p ++ v ->
    Exists fun y : Nat -> List Bool => Runs (wencP s u) (4 * q.length + 1) 2 x 9 y /\ y s = [] /\
      y u = encW (revApp q p) ++ v /\ (forall i, Nat.beq i s = false -> Nat.beq i u = false -> y i = x i)
  | [], p, v, x, hs, hu => ⟨x, run1_popE (wencP s u) 2 s 9 3 6 rfl x hs, hs, hu, fun _ _ _ => rfl⟩
  | c :: q, p, v, x, hs, hu => by
    have s1 : Runs (wencP s u) 1 2 x (cond c 6 3) (upd x s q) := by
      cases c with
      | false => exact run1_pop0 (wencP s u) 2 s 9 3 6 rfl x q hs
      | true => exact run1_pop1 (wencP s u) 2 s 9 3 6 rfl x q hs
    let x1 := upd x s q
    let x2 := upd x1 u (c :: x1 u)
    let x3 := upd x2 u (true :: x2 u)
    have pre : Runs (wencP s u) 4 2 x 2 x3 := by
      cases c with
      | false =>
        have s2 := run1_push (wencP s u) 3 u false rfl x1
        have s3 := run1_push (wencP s u) 4 u true rfl x2
        have s4 := run1_jmp (wencP s u) 5 2 rfl x3
        exact runs_seq _ 3 1 2 5 2 x _ _ (runs_seq _ 2 1 2 4 5 x _ _ (runs_seq _ 1 1 2 3 4 x _ _ s1 s2) s3) s4
      | true =>
        have s2 := run1_push (wencP s u) 6 u true rfl x1
        have s3 := run1_push (wencP s u) 7 u true rfl x2
        have s4 := run1_jmp (wencP s u) 8 2 rfl x3
        exact runs_seq _ 3 1 2 8 2 x _ _ (runs_seq _ 2 1 2 7 8 x _ _ (runs_seq _ 1 1 2 6 7 x _ _ s1 s2) s3) s4
    have x1u : x1 u = encW p ++ v := by
      show upd x s q u = _
      rw [upd_other x s u q (ne_sym s u hsu), hu]
    have x3s : x3 s = q := by
      show upd x2 u _ s = q
      rw [upd_other _ u s _ hsu]
      show upd x1 u _ s = q
      rw [upd_other _ u s _ hsu]; exact upd_same x s q
    have x3u : x3 u = encW (c :: p) ++ v := by
      show upd x2 u (true :: x2 u) u = _
      rw [upd_same]
      show true :: upd x1 u (c :: x1 u) u = _
      rw [upd_same, x1u]; rfl
    have ⟨y, hy, hys, hyu, hyo⟩ := wloop s u hsu q (c :: p) v x3 x3s x3u
    have all := runs_seq _ 4 (4 * q.length + 1) 2 2 9 x x3 y pre hy
    have en : 4 + (4 * q.length + 1) = 4 * (c :: q).length + 1 := by
      show 4 + (4 * q.length + 1) = 4 * (q.length + 1) + 1
      rw [Nat.left_distrib, Nat.mul_one, ← Nat.add_assoc, Nat.add_comm 4 (4 * q.length)]
    rw [en] at all
    refine ⟨y, all, hys, hyu, fun i his hiu => ?_⟩
    rw [hyo i his hiu]
    show upd (upd (upd x s q) u _) u _ i = x i
    rw [upd_other _ u i _ hiu, upd_other _ u i _ hiu]; exact upd_other x s i q his

/-- **Writing a word back: u becomes encW (revApp q []) ++ u in 4 |q| + 3 steps.** -/
theorem wenc_run (s u : Nat) (hsu : Nat.beq s u = false) (q v : List Bool) (x : Nat -> List Bool)
    (hs : x s = q) (hu : x u = v) :
    Exists fun y : Nat -> List Bool => Runs (wencP s u) (2 + (4 * q.length + 1)) 0 x 9 y /\ y s = [] /\
      y u = encW (revApp q []) ++ v /\ (forall i, Nat.beq i s = false -> Nat.beq i u = false -> y i = x i) := by
  have s1 := run1_push (wencP s u) 0 u false rfl x
  let x1 := upd x u (false :: x u)
  have s2 := run1_push (wencP s u) 1 u false rfl x1
  let x2 := upd x1 u (false :: x1 u)
  have x2s : x2 s = q := by
    show upd x1 u _ s = q
    rw [upd_other _ u s _ hsu]
    show upd x u _ s = q
    rw [upd_other _ u s _ hsu]; exact hs
  have x2u : x2 u = encW [] ++ v := by
    show upd x1 u (false :: x1 u) u = _
    rw [upd_same]
    show false :: upd x u (false :: x u) u = _
    rw [upd_same, hu]; rfl
  have ⟨y, hy, hys, hyu, hyo⟩ := wloop s u hsu q [] v x2 x2s x2u
  refine ⟨y, runs_seq _ 2 _ 0 2 9 x x2 y (runs_seq _ 1 1 0 1 2 x x1 x2 s1 s2) hy, hys, hyu, fun i his hiu => ?_⟩
  rw [hyo i his hiu]
  show upd (upd x u _) u _ i = x i
  rw [upd_other _ u i _ hiu]; exact upd_other x u i _ hiu

end Found.Pnp2878

#print axioms Found.Pnp2878.wloop
#print axioms Found.Pnp2878.wenc_run

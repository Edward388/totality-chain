/-
  T330 piece 2905. found/Pnp2905 -- cell 3, step C2c-6c: one block of the conversion and the forward loop.
  cv_blk: from 2 back to 2, a tagged block of n empty masks on register 9 becomes the one-word block
  [revApp (incN n (rep W false)) []] pushed onto register 10 (the counter written most significant bit first, the word
  format of the zeta table, Pnp2891). cv_fwd: over a table of such blocks (all masks empty, AllLen 0 of Pnp2902) the
  loop ends at 32 with register 10 = outC bs _; outC bs (tbl A r) = tbl (revC bs A) r (outC_eq): the one-word blocks in
  reverse block order.
    * emp_len, wd, cvBN, cv_blk, outC, cvF, cv_fwd, revC, outC_eq.
  CIC dependence: none.
-/
import found.Pnp2904
namespace Found.Pnp2905
set_option autoImplicit false
open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_push)
open Found.Pnp2883 (runsI_fragI)
open Found.Pnp2876 (encW endB)
open Found.Pnp2880 (wenc_run)
open Found.Pnp2885 (catR)
open Found.Pnp2889 (tbl)
open Found.Pnp2869 (rep)
open Found.Pnp2903 (incN)
open Found.Pnp2899 (tblM)
open Found.Pnp2900 (up2)
open Found.Pnp2902 (LenM AllLen)
open Found.Pnp2904 (cvP fE emp cntN zero_cnt cnt_loop)

theorem emp_len : forall (B : List (List Bool)), LenM 0 B -> B = emp B.length
  | [], _ => rfl
  | [] :: B, h => congrArg (List.cons []) (emp_len B h.2)
  | (_ :: _) :: _, h => Nat.noConfusion h.1

/-- the word of a block of n empty masks. -/
def wd (W n : Nat) : List Bool := revApp (incN n (rep W false)) []

def cvBN (W n : Nat) : Nat :=
  1 + ((4 * W + 1) + (3 * W + 1)) + cntN n (rep W false) + 1 + 1 + (2 + (4 * (incN n (rep W false)).length + 1)) + 1

/-- **One block of the conversion.** -/
theorem cv_blk (W n : Nat) (T : List Bool) (x : Nat -> List Bool)
    (h9 : x 9 = true :: catR (emp n) (endB ++ T)) (h3 : x 3 = rep W true) (h1 : x 1 = []) (h2 : x 2 = [])
    (h4 : x 4 = []) :
    Exists fun y : Nat -> List Bool => RunsI cvP (cvBN W n) 2 x 2 y /\ y 9 = T /\ y 3 = rep W true /\ y 1 = [] /\
      y 2 = [] /\ y 4 = [] /\ y 0 = x 0 /\ y 10 = catR [wd W n] (endB ++ x 10) /\ (forall i, 10 < i -> y i = x i) := by
  have s1 := run1I_pop1 cvP 2 9 32 32 3 rfl x (catR (emp n) (endB ++ T)) h9
  let xa := upd x 9 (catR (emp n) (endB ++ T))
  have ao : forall i, Nat.beq i 9 = false -> xa i = x i := fun i hi => upd_other x 9 i _ hi
  have ⟨y1, r1, b3, b1, b4, bo⟩ := zero_cnt W xa ((ao 3 rfl).trans h3) ((ao 1 rfl).trans h1) ((ao 4 rfl).trans h4)
  have ⟨y2, r2, c9, c1, c2, co⟩ := cnt_loop n (rep W false) T y1 ((bo 9 rfl rfl rfl).trans (upd_same x 9 _)) b1
    ((bo 2 rfl rfl rfl).trans ((ao 2 rfl).trans h2))
  have s3 := run1I_push cvP 20 10 true rfl y2
  let xc := upd y2 10 (true :: y2 10)
  have s4 := run1I_push cvP 21 10 false rfl xc
  let xd := upd xc 10 (false :: xc 10)
  have dO : forall i, Nat.beq i 10 = false -> xd i = y2 i := fun i hi => up2 y2 10 i _ _ hi
  have y10 : y2 10 = x 10 := (co 10 rfl rfl rfl).trans ((bo 10 rfl rfl rfl).trans (ao 10 rfl))
  have d10 : xd 10 = endB ++ x 10 := by
    show upd xc 10 _ 10 = _
    rw [upd_same]
    show false :: upd y2 10 (true :: y2 10) 10 = _
    rw [upd_same, y10]; rfl
  have ⟨y3, r3r, e1, e10, eo⟩ := wenc_run 1 10 rfl (incN n (rep W false)) (endB ++ x 10) xd ((dO 1 rfl).trans c1) d10
  have r3 : RunsI cvP (2 + (4 * (incN n (rep W false)).length + 1)) 22 xd 31 y3 := runsI_fragI cvP 22 _ fE _ 0 9 xd y3 r3r
  have s5 := run1I_jmp cvP 31 2 rfl y3
  have all := runsI_seq _ _ _ 2 31 2 x y3 y3 (runsI_seq _ _ _ 2 22 31 x xd y3 (runsI_seq _ _ _ 2 21 22 x xc xd
    (runsI_seq _ _ _ 2 20 21 x y2 xc (runsI_seq _ _ _ 2 10 20 x y1 y2 (runsI_seq _ _ _ 2 3 10 x xa y1 s1 r1) r2) s3) s4)
    r3) s5
  refine ⟨y3, all, ?_, ?_, e1, ?_, ?_, ?_, e10, fun i hi => ?_⟩
  · rw [eo 9 rfl rfl, dO 9 rfl, c9]
  · rw [eo 3 rfl rfl, dO 3 rfl, co 3 rfl rfl rfl, b3]
  · rw [eo 2 rfl rfl, dO 2 rfl, c2]
  · rw [eo 4 rfl rfl, dO 4 rfl, co 4 rfl rfl rfl, b4]
  · rw [eo 0 rfl rfl, dO 0 rfl, co 0 rfl rfl rfl, bo 0 rfl rfl rfl, ao 0 rfl]
  · have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    rw [eo _ rfl rfl, dO _ rfl, co _ rfl rfl rfl, bo _ rfl rfl rfl, ao _ rfl]

def outC (W : Nat) : List (List (List Bool)) -> List Bool -> List Bool
  | [], t => t
  | B :: bs, t => outC W bs (catR [wd W B.length] (endB ++ t))

def cvF (W : Nat) : List (List (List Bool)) -> Nat
  | [] => 1
  | B :: bs => cvBN W B.length + cvF W bs

/-- **The forward loop of the conversion.** -/
theorem cv_fwd (W : Nat) : forall (bs : List (List (List Bool))) (R : List Bool) (x : Nat -> List Bool), AllLen 0 bs ->
    x 9 = tblM bs R -> x 3 = rep W true -> x 1 = [] -> x 2 = [] -> x 4 = [] ->
    Exists fun y : Nat -> List Bool => RunsI cvP (cvF W bs) 2 x 32 y /\ y 9 = R /\ y 3 = rep W true /\ y 1 = [] /\
      y 2 = [] /\ y 4 = [] /\ y 0 = x 0 /\ y 10 = outC W bs (x 10) /\ (forall i, 10 < i -> y i = x i)
  | [], R, x, _, h9, h3, h1, h2, h4 => by
    have q := run1I_pop0 cvP 2 9 32 32 3 rfl x R h9
    refine ⟨_, q, upd_same x 9 R, (upd_other x 9 3 R rfl).trans h3, (upd_other x 9 1 R rfl).trans h1,
      (upd_other x 9 2 R rfl).trans h2, (upd_other x 9 4 R rfl).trans h4, upd_other x 9 0 R rfl, upd_other x 9 10 R rfl,
      fun i hi => ?_⟩
    have ⟨j, hj⟩ := Nat.le.dest hi
    rw [Nat.add_comm] at hj
    rw [← hj]
    exact upd_other x 9 _ R rfl
  | B :: bs, R, x, hl, h9, h3, h1, h2, h4 => by
    have hB : B = emp B.length := emp_len B hl.1
    have h9' : x 9 = true :: catR (emp B.length) (endB ++ tblM bs R) := by rw [h9, ← hB]; rfl
    have ⟨y1, q1, a9, a3, a1, a2, a4, a0, a10, ao⟩ := cv_blk W B.length (tblM bs R) x h9' h3 h1 h2 h4
    have ⟨y, q, b9, b3, b1, b2, b4, b0, b10, bo⟩ := cv_fwd W bs R y1 hl.2 a9 a3 a1 a2 a4
    refine ⟨y, runsI_seq _ _ _ 2 2 32 x y1 y q1 q, b9, b3, b1, b2, b4, b0.trans a0, ?_, fun i hi => (bo i hi).trans (ao i hi)⟩
    rw [b10, a10]
    rfl

def revC (W : Nat) : List (List (List Bool)) -> List (List (List Bool)) -> List (List (List Bool))
  | [], A => A
  | B :: bs, A => revC W bs ([wd W B.length] :: A)

/-- **The forward loop writes the one-word blocks in reverse block order.** -/
theorem outC_eq (W : Nat) : forall (bs A : List (List (List Bool))) (r : List Bool), outC W bs (tbl A r) = tbl (revC W bs A) r
  | [], _, _ => rfl
  | B :: bs, A, r => outC_eq W bs ([wd W B.length] :: A) r

end Found.Pnp2905

#print axioms Found.Pnp2905.emp_len
#print axioms Found.Pnp2905.cv_blk
#print axioms Found.Pnp2905.cv_fwd
#print axioms Found.Pnp2905.outC_eq

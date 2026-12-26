/-
  T330 piece 3136. found/Pnp3136 -- chain 3, step C3-7 s4 (TLA9f-16c, route R2): trimming and the seed field product
  as TL terms. trimT is a right fold whose step keeps x :: acc when acc is not empty and otherwise drops x when it is 0
  (den_trimT = trimN of Pnp3132). qmulT a b ng p d = trimT (remT (trimT (mulLT a b p)) ng p d), with mulLT of Pnp3134
  and remT of Pnp3124, has the meaning qmulN q (g0 :: g) a b (den_qmulT), so with vl_qmul of Pnp3132 it is the product
  of the field F_p[x]/(g0 :: g ++ [1]) on value lists.
    * stepTr, trimT, stepTr_val, trim_run, den_trimT, qmulT, den_qmulT.
  CIC dependence: none.
-/
import found.Pnp3134
import found.Pnp3124
namespace Found.Pnp3136
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (isZT)
open Found.Pnp3055 (mapMd lrec_congr)
open Found.Pnp3057 (mulL)
open Found.Pnp3116 (divN)
open Found.Pnp3124 (remT rem_divT)
open Found.Pnp3132 (czN trimN mulLN qmulN)
open Found.Pnp3134 (mulLT den_mulLT)

section
variable {G : List Ty}

abbrev LN : Ty := .list .nat

def stepTr : Tm (LN :: .nat :: LN :: G) LN :=
  .listcase (.var .z) (.ite (isZT (.var (.s .z))) .nil (.cons (.var (.s .z)) .nil))
    (.cons (.var (.s (.s (.s .z)))) (.var (.s (.s .z))))

/-- trailing zeros removed, as a TL term. -/
def trimT (l : Tm G LN) : Tm G LN := .listrec l .nil stepTr

theorem stepTr_val (r : Env G) (x : Nat) (tl acc : List Nat) :
    den (G := LN :: .nat :: LN :: G) stepTr (Env.cons acc (Env.cons x (Env.cons tl r))) = czN x acc := by
  cases acc with
  | nil =>
    cases x with
    | zero => rfl
    | succ _ => rfl
  | cons _ _ => rfl

theorem trim_run : forall l : List Nat, lrec ([] : List Nat) (fun x _ acc => czN x acc) l = trimN l
  | [] => rfl
  | x :: l => congrArg (czN x) (trim_run l)

/-- **the meaning of trimT.** -/
theorem den_trimT (l : Tm G LN) (r : Env G) : den (trimT l) r = trimN (den l r) := by
  have e1 := lrec_congr (A := List Nat) (B := Nat) ([] : List Nat)
    (fun x tl acc => den (G := LN :: .nat :: LN :: G) stepTr (Env.cons acc (Env.cons x (Env.cons tl r))))
    (fun x _ acc => czN x acc) (stepTr_val r) (den l r)
  exact e1.trans (trim_run (den l r))

/-- the product in F_p[x]/(g0 :: g ++ [1]) on value lists, as a TL term. -/
def qmulT (a b ng : Tm G LN) (p d : Tm G .nat) : Tm G LN := trimT (remT (trimT (mulLT a b p)) ng p d)

/-- **the meaning of qmulT.** -/
theorem den_qmulT (q g0 : Nat) (g : List Nat) (a b ng : Tm G LN) (p d : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (qmulT a b ng p d) r = qmulN q (g0 :: g) (den a r) (den b r) := by
  unfold qmulT
  rw [den_trimT, rem_divT q g0 g _ ng p d r hp hng hd, den_trimT, den_mulLT q a b p r hp]
  rfl

end

end Found.Pnp3136

#print axioms Found.Pnp3136.stepTr_val
#print axioms Found.Pnp3136.trim_run
#print axioms Found.Pnp3136.den_trimT
#print axioms Found.Pnp3136.den_qmulT

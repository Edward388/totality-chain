/-
  T330 piece 3090. found/Pnp3090 -- H67 route (i), MagU piece MU3c-20c: the environment code on an invariant state.
  A VL list code of n items each of code length at most E has length at most n(2E+2)+2 (vcL_le); a bit has code
  length at most 8 (vcB_le). So an answer-point pair with |answer| <= M and point code <= P has code length at most
  36M+6+P (pair_le), and the round's environment (current point, candidate list) has code length at most
  envB m M K P := 2(12m+6+P) + 2(K(2(36M+6+P)+2)+2) + 6 on a state with the invariant (hE_inv). This is the
  hypothesis hE of the round loop.
    * vcL_le, vcB_le, pair_le, envB, hE_inv.
  CIC dependence: none.
-/
import found.Pnp3089
namespace Found.Pnp3090
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Pnp3028 (CT)
open Found.Pnp3065 (usOf)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3080 (InvL)
open Found.Pnp3082 (BdS)
open Found.Pnp3088 (usOf_len usOf_mem dec_invL)
open Found.Pnp3089 (hy_inv)

variable {T : Ty}

theorem ar1 (a n E r : Nat) (ha : a <= E) (hr : r <= n * (2 * E + 2) + 2) :
    a + a + 2 + r <= (n + 1) * (2 * E + 2) + 2 := by
  have e : (n + 1) * (2 * E + 2) + 2 = (E + E + 2) + (n * (2 * E + 2) + 2) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha ha) (Nat.le_refl 2)) hr

/-- **a list code.** -/
theorem vcL_le {A : Type} (f : A -> V) (E : Nat) : forall l : List A, (forall a, List.Mem a l -> (cV (f a)).length <= E) ->
    (cV (vcL f l)).length <= l.length * (2 * E + 2) + 2
  | [], _ => Nat.le_add_left 2 _
  | a :: l, h => by
    show (enc (cV (f a)) (cV (vcL f l))).length <= (l.length + 1) * (2 * E + 2) + 2
    rw [enc_len]
    exact ar1 _ _ _ _ (h a (List.Mem.head l)) (vcL_le f E l (fun b hb => h b (List.Mem.tail a hb)))

theorem vcB_le : forall b : Bool, (cV (vcB b)).length <= 8
  | false => Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 5))
  | true => Nat.le_refl 8

theorem ar2 (M a q P : Nat) (ha : a <= M * (2 * 8 + 2) + 2) (hq : q <= P) : a + a + 2 + q <= 36 * M + 6 + P := by
  have e : 36 * M + 6 + P = (M * (2 * 8 + 2) + 2) + (M * (2 * 8 + 2) + 2) + 2 + P := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha ha) (Nat.le_refl 2)) hq

/-- **an answer-point pair code.** -/
theorem pair_le (M P : Nat) (ans : List Bool) (q : Ty.D T) (hM : ans.length <= M) (hq : (cV (vc T q)).length <= P) :
    (cV (vc (.prod (.list .bool) T) ((ans, q) : Ty.D (.prod (.list .bool) T)))).length <= 36 * M + 6 + P := by
  show (enc (cV (vcL vcB ans)) (cV (vc T q))).length <= _
  rw [enc_len]
  exact ar2 M _ _ P (Nat.le_trans (vcL_le vcB 8 ans (fun b _ => vcB_le b))
    (Nat.add_le_add (Nat.mul_le_mul_right _ hM) (Nat.le_refl 2))) hq

/-- the environment bound. -/
def envB (m M K P : Nat) : Nat := 2 * (12 * m + 6 + P) + 2 * (K * (2 * (36 * M + 6 + P) + 2) + 2) + 6

theorem ar3 (a b A B : Nat) (ha : a <= A) (hb : b <= B) : a + a + 2 + (b + b + 2 + 2) <= 2 * A + 2 * B + 6 := by
  have e : 2 * A + 2 * B + 6 = A + A + 2 + (B + B + 2 + 2) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha ha) (Nat.le_refl 2))
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb hb) (Nat.le_refl 2)) (Nat.le_refl 2))

theorem pair_leP (M P : Nat) : forall p : List Bool × Ty.D T, p.1.length <= M -> (cV (vc T p.2)).length <= P ->
    (cV (vc (.prod (.list .bool) T) (p : Ty.D (.prod (.list .bool) T)))).length <= 36 * M + 6 + P
  | (ans, q), h1, h2 => pair_le M P ans q h1 h2

/-- **the hypothesis hE on an invariant state.** -/
theorem hE_inv (qf : List Bool -> List Bool) (pt : List Bool -> Ty.D T) (m M K P : Nat) (PB : Ty.D T -> Prop)
    (hP : forall q, PB q -> (cV (vc T q)).length <= P)
    (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL (BdS m PB) xs ys cR s)
    (hx : xs.length <= M) (hy : ys.length <= K) (hpt : forall y, List.Mem y ys -> (cV (vc T (pt y))).length <= P) :
    (cV (envCode (Env.cons (t := CT T) (yaS T s)
      (Env.cons (t := .list (.prod (.list .bool) T)) (usOf qf pt (c0S s) (xsS s) (ysS s)) Env.nil)))).length <= envB m M K P := by
  have hd := dec_invL (BdS m PB) xs ys cR s h
  have hA := (hy_inv m P PB hP xs ys cR s h).1
  have hB : (cV (vcL (vc (.prod (.list .bool) T)) (usOf qf pt (c0S s) (xsS s) (ysS s)))).length <=
      K * (2 * (36 * M + 6 + P) + 2) + 2 :=
    Nat.le_trans (vcL_le _ (36 * M + 6 + P) _ (fun p hp =>
        have hm := usOf_mem qf pt (c0S s) (xsS s) (ysS s) p hp
        pair_leP M P p (by rw [hm.1, hd.1]; exact hx)
          (match hm.2 with | Exists.intro y hy' => by rw [← hy'.2]; exact hpt y (hd.2 ▸ hy'.1))))
      (Nat.add_le_add (Nat.mul_le_mul_right _ ((usOf_len qf pt (c0S s) (xsS s) (ysS s)).trans (congrArg List.length hd.2) ▸ hy)) (Nat.le_refl 2))
  show (enc (cV (vc (CT T) (yaS T s))) (enc (cV (vcL (vc (.prod (.list .bool) T)) (usOf qf pt (c0S s) (xsS s) (ysS s)))) NIL)).length <= _
  rw [enc_len, enc_len]
  exact ar3 _ _ _ _ hA hB

end Found.Pnp3090

#print axioms Found.Pnp3090.ar1
#print axioms Found.Pnp3090.vcL_le
#print axioms Found.Pnp3090.vcB_le
#print axioms Found.Pnp3090.ar2
#print axioms Found.Pnp3090.pair_le
#print axioms Found.Pnp3090.ar3
#print axioms Found.Pnp3090.pair_leP
#print axioms Found.Pnp3090.hE_inv

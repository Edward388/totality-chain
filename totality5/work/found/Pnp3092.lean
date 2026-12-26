/-
  T330 piece 3092. found/Pnp3092 -- H67 route (i), MagU piece MU3c-21b: the counts on a loop state are below its length.
  A cList code of n strings has length at least 2n (cList_ge), so on a state with the invariant InvL the seed count
  |xs| and the candidate count |ys| are at most the state's length (xs_le_st, ys_le_st, from inp_len of Pnp3084).
  envPE is a polynomial expression for envB of Pnp3090 (pe_envPE), and envB is monotone (envB_mono).
    * cList_ge, xs_le_st, ys_le_st, envPE, pe_envPE, envB_mono.
  CIC dependence: none.
-/
import found.Pnp3091
namespace Found.Pnp3092
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3080 (InvL)
open Found.Pnp3084 (inp_len)
open Found.Pnp3090 (envB)

variable {T : Ty}

theorem ar1 (a r n : Nat) (h : 2 * n <= r) : 2 * (n + 1) <= a + a + 2 + r := by
  have e : 2 * (n + 1) = 2 * n + 2 := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right h 2) (by
    have e2 : a + a + 2 + r = r + 2 + (a + a) := by lib_nat
    rw [e2]; exact Nat.le_add_right _ _)

theorem cList_ge : forall xs : List (List Bool), 2 * xs.length <= (cList (fun x => x) xs).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    show 2 * (xs.length + 1) <= (enc x (cList (fun x => x) xs)).length
    rw [enc_len]
    exact ar1 _ _ _ (cList_ge xs)

theorem ar2 (n a b c d : Nat) (h : 2 * n <= a) : n <= 4 * a + 4 * b + 2 * c + 2 * d + 12 := by
  have e : 4 * a + 4 * b + 2 * c + 2 * d + 12 = a + (3 * a + 4 * b + 2 * c + 2 * d + 12) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left n n) (by rw [← Nat.two_mul]; exact h)) (Nat.le_add_right _ _)

theorem ar3 (n a b c d : Nat) (h : 2 * n <= d) : n <= 4 * a + 4 * b + 2 * c + 2 * d + 12 := by
  have e : 4 * a + 4 * b + 2 * c + 2 * d + 12 = d + (4 * a + 4 * b + 2 * c + d + 12) := by lib_nat
  rw [e]
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left n n) (by rw [← Nat.two_mul]; exact h)) (Nat.le_add_right _ _)

theorem xs_le_st (Bd : Ty.D (CT T) -> Prop) (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL Bd xs ys cR s) :
    xs.length <= s.length :=
  match h with
  | Exists.intro _ hy => by
    rw [hy.1, inp_len]
    exact ar2 _ _ _ _ _ (cList_ge xs)

theorem ys_le_st (Bd : Ty.D (CT T) -> Prop) (xs ys : List (List Bool)) (cR s : List Bool) (h : InvL Bd xs ys cR s) :
    ys.length <= s.length :=
  match h with
  | Exists.intro _ hy => by
    rw [hy.1, inp_len]
    exact ar3 _ _ _ _ _ (cList_ge ys)

/-- the polynomial of the environment bound. -/
def envPE (m M K P : PE) : PE :=
  .add (.add (.mul (.c 2) (.add (.add (.mul (.c 12) m) (.c 6)) P))
    (.mul (.c 2) (.add (.mul K (.add (.mul (.c 2) (.add (.add (.mul (.c 36) M) (.c 6)) P)) (.c 2))) (.c 2)))) (.c 6)

theorem pe_envPE (m M K P : PE) (n : Nat) : pe (envPE m M K P) n = envB (pe m n) (pe M n) (pe K n) (pe P n) := rfl

theorem lin (a b : Nat) {x y : Nat} (h : x <= y) : a * x + b <= a * y + b :=
  Nat.add_le_add (Nat.mul_le_mul_left a h) (Nat.le_refl b)

theorem envB_mono (m M K P m' M' K' P' : Nat) (h1 : m <= m') (h2 : M <= M') (h3 : K <= K') (h4 : P <= P') :
    envB m M K P <= envB m' M' K' P' :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.add_le_add (lin 12 6 h1) h4))
    (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul h3
      (lin 2 2 (Nat.add_le_add (lin 36 6 h2) h4))) (Nat.le_refl 2)))) (Nat.le_refl 6)

end Found.Pnp3092

#print axioms Found.Pnp3092.ar1
#print axioms Found.Pnp3092.cList_ge
#print axioms Found.Pnp3092.ar2
#print axioms Found.Pnp3092.ar3
#print axioms Found.Pnp3092.xs_le_st
#print axioms Found.Pnp3092.ys_le_st
#print axioms Found.Pnp3092.pe_envPE
#print axioms Found.Pnp3092.lin
#print axioms Found.Pnp3092.envB_mono

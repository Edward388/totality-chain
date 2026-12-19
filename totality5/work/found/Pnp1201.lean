/-
  T330 piece 1201. found/Pnp1201 -- the simulator with the pre-check runs within 13000 n + 800 steps,
  with the same constants for every simulated program (route (a)-2, PNP_MAP note 91 progress 15,
  step (s4c): n is the length of string 0, the code of the program followed by the unary budget
  T' + 1. In the pass case the run apart from the pre-check is at most Z^28 (T' + 1) <= sp <= n
  (Pnp1200, Pnp1182), the pre-check is linear in n with absolute constants (B8 with S <= 41 n,
  p <= n, T <= n), and in the fail case the setup bound SB2 is at most 99 n + 75 because the
  program code, its header fields and the budget are all written in string 0).

  sumA_le, sumF_le, hdr_le, T_le, B8_mono, B8_lin, SB2_lin, Af28, Bf28, pass_sum, fail_sum, diag_unif.
    * sumA_le, sumF_le, hdr_le, T_le, B8_mono, B8_lin, SB2_lin, Af28, Bf28, pass_sum, fail_sum; diag_unif.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1200
import found.Pnp1196
import found.Pnp1182
import found.Pnp1169
import found.Pnp766

namespace Found.Pnp1201

set_option autoImplicit false

open Found.Pnp760 (unA)
open Found.Pnp774 (IIns)
open Found.Pnp805 (nthS)
open Found.Pnp822 (encP)
open Found.Pnp843 (costF sumA)
open Found.Pnp847 (costP)
open Found.Pnp925 (RdAgree)
open Found.Pnp1174 (sumF)
open Found.Pnp1179 (pw)
open Found.Pnp1181 (sp Kn)
open Found.Pnp1189 (Af Bf)
open Found.Pnp1190 (B8)
open Found.Pnp1193 (nf SB2 PB)
open Found.Pnp1196 (CondC)
open Found.Pnp1197 (MT UT)
open Found.Pnp1200 (Zn)

theorem sumA_le : forall l : List Nat, sumA l <= costF l
  | [] => Nat.le_refl _
  | a :: l => by
    show sumA l + a <= 12 * a + 10 + costF l
    have h : a <= 12 * a + 10 := Nat.le_trans (Nat.le_mul_of_pos_left a (Nat.succ_pos 11)) (Nat.le_add_right _ 10)
    rw [Nat.add_comm (sumA l) a]
    exact Nat.add_le_add h (sumA_le l)

theorem sumF_le : forall P : List IIns, sumF P <= costP P
  | [] => Nat.le_refl _
  | i :: p => by
    show sumF p + sumA (Found.Pnp844.flds i) <= costF (Found.Pnp844.flds i) + 41 + costP p
    rw [Nat.add_comm (sumF p) _]
    exact Nat.add_le_add (Nat.le_trans (sumA_le _) (Nat.le_add_right _ 41)) (sumF_le p)

theorem hdr_le (w K a c : Nat) (P' : List IIns) :
    costF [w, K, 1, 1, 1] + costF [a, c, 2, 2, 2] <= costP (nf w K a c P') := by
  show costF [w, K, 1, 1, 1] + costF [a, c, 2, 2, 2] <= costF [w, K, 1, 1, 1] + 41 + (costF [a, c, 2, 2, 2] + 41 + costP P')
  exact Nat.add_le_add (Nat.le_add_right _ 41) (Nat.le_trans (Nat.le_add_right _ 41) (Nat.le_add_right _ _))

theorem T_le (P : List IIns) (T' : Nat) (rest : List Bool) : T' + 1 <= (encP P (unA (T' + 1) rest)).length := by
  have h1 : (unA (T' + 1) rest).length = rest.length + (T' + 1) + 1 := Found.Pnp766.len_unA_le (T' + 1) rest
  have h2 : (unA (T' + 1) rest).length <= (encP P (unA (T' + 1) rest)).length := s_len P _
  rw [h1] at h2
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)) h2
where
  s_len : forall (P : List IIns) (s : List Bool), s.length <= (encP P s).length
    | [], s => Nat.le_succ _
    | i :: p, s => by
      rw [Found.Pnp1169.len_encP]
      exact Nat.le_trans (s_len p s) (Nat.le_add_right _ _)

theorem B8_mono (n S p T Z m S' p' T' Z' : Nat) (hS : S <= S') (hp : p <= p') (hT : T <= T') (hZ : Z <= Z') :
    B8 n S p T Z m <= B8 n S' p' T' Z' m :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hS) 2) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hp) 2)) 1) 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hT) 2))
    (Nat.mul_le_mul_left m (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hZ) 2))

theorem g_B8 (A C D E n : Nat) :
    (A * n + 1) + (A * n + 2) + (C * (D * n) + 2) + (C * n + 2) + 1 + 1 + (C * n + 2) + E * (C * (n + D * n + 2) + 2) =
    (A + A + C * D + C + C + E * C + E * C * D) * n + (11 + E * (C * 2 + 2)) := by lib_nat
theorem g_pass (A B C D E F n : Nat) :
    n + (A * n + B + (C * n + D) + (n + 1)) + (E * n + F) = (1 + A + C + 1 + E) * n + (B + D + 1 + F) := by lib_nat
theorem g_fail (A B C D E F G H n : Nat) :
    1 + (A * n + B) + (C * n + D + (E * n + F)) + (A * n + B + 3) + (G * n + H) =
    (A + C + E + A + G) * n + (1 + B + D + F + B + 3 + H) := by lib_nat
theorem g_SBn (A B c n : Nat) : A * n + A * n + n + B * n + c = (A + A + 1 + B) * n + c := by lib_nat
theorem e_B8 (n : Nat) : B8 n (41 * n) n n (n + 41 * n + 2) 28 = 8557 * n + 459 := by
  show (12 * n + 1) + (12 * n + 2) + (7 * (41 * n) + 2) + (7 * n + 2) + 1 + 1 + (7 * n + 2) + 28 * (7 * (n + 41 * n + 2) + 2) = _
  exact g_B8 12 7 41 28 n

theorem B8_lin (n S p T : Nat) (hS : S <= 41 * n) (hp : p <= n) (hT : T <= n) :
    B8 n S p T (p + S + 2) 28 <= 8557 * n + 459 := by
  rw [<- e_B8 n]
  exact B8_mono n S p T _ 28 _ _ _ _ hS hp hT (Nat.add_le_add_right (Nat.add_le_add hp hS) 2)

theorem e_SB (cp p T c1 c2 : Nat) :
    cp + p + 1 + 9 + (12 * T + 10) + (4 * T + 1) + (27 + c1 + 27 + c2) = cp + (c1 + c2) + p + 16 * T + 75 := by lib_nat

theorem e_SBn (n : Nat) : 41 * n + 41 * n + n + 16 * n + 75 = 99 * n + 75 := g_SBn 41 16 75 n

theorem SB2_lin (w K a c : Nat) (P' : List IIns) (T' : Nat) (rest : List Bool) :
    SB2 w K a c (nf w K a c P') (T' + 1) <= 99 * (encP (nf w K a c P') (unA (T' + 1) rest)).length + 75 := by
  have hc := Found.Pnp1169.costP_le (unA (T' + 1) rest) (nf w K a c P')
  show costP (nf w K a c P') + (nf w K a c P').length + 1 + 9 + (12 * (T' + 1) + 10) + (4 * (T' + 1) + 1) +
    (27 + costF [w, K, 1, 1, 1] + 27 + costF [a, c, 2, 2, 2]) <= _
  rw [e_SB, <- e_SBn]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc (Nat.le_trans (hdr_le w K a c P') hc))
    (Found.Pnp1169.len_le _ _)) (Nat.mul_le_mul_left 16 (T_le _ T' rest))) 75

theorem Af28 : Af 28 = 4176 := rfl

theorem Bf28 : Bf 28 = 115 := rfl

theorem Kn28 : Kn 28 = 287 := rfl

theorem e_pass (SB P U M : Nat) : 1 + SB + P + U + (M + U + 3) = (1 + SB + U + (M + U + 3)) + P := by lib_nat

theorem e_passn (n : Nat) : n + (8557 * n + 459 + (287 * n + 2) + (n + 1)) <= 13000 * n + 800 := by
  have e : n + (8557 * n + 459 + (287 * n + 2) + (n + 1)) + (4154 * n + 338) = 13000 * n + 800 :=
    g_pass 8557 459 287 2 4154 338 n
  rw [<- e]
  exact Nat.le_add_right _ _

theorem pass_sum (n sp e R B8v : Nat) (hR : R <= sp) (he : sp + e = n) (hB : B8v <= 8557 * n + 459) :
    R + (B8v + (287 * sp + 2) + (e + 1)) <= 13000 * n + 800 := by
  have hs : sp <= n := by rw [<- he]; exact Nat.le_add_right _ _
  have hen : e <= n := by rw [<- he]; exact Nat.le_add_left _ _
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans hR hs) (Nat.add_le_add (Nat.add_le_add hB
    (Nat.add_le_add_right (Nat.mul_le_mul_left 287 hs) 2)) (Nat.add_le_add_right hen 1))) (e_passn n)

theorem e_failn (n : Nat) : 1 + (99 * n + 75) + (8557 * n + 459 + (4176 * n + 115)) + (99 * n + 75 + 3) + (69 * n + 72) = 13000 * n + 800 :=
  g_fail 99 75 8557 459 4176 115 69 72 n

theorem fail_sum (n SB B8v : Nat) (hS : SB <= 99 * n + 75) (hB : B8v <= 8557 * n + 459) :
    1 + SB + (B8v + (4176 * n + 115)) + (SB + 3) <= 13000 * n + 800 := by
  rw [<- e_failn n]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hS 1) (Nat.add_le_add_right hB _))
    (Nat.add_le_add_right hS 3)) (Nat.le_add_right _ _)

theorem diag_unif (xs : List (List Bool)) (w K a c : Nat) (P' : List IIns) (T' : Nat) (rest : List Bool)
    (hk : nthS xs 0 = some (encP (nf w K a c P') (unA (T' + 1) rest)))
    (s : List Bool) (hs : nthS xs 3 = some s) (hPw : (nf w K a c P').length <= w)
    (xsim : List (List Bool)) (hRd : forall p1 ins p2, nf w K a c P' = p1 ++ ins :: p2 -> RdAgree xs xsim 0 1 2 5 ins) :
    (sp (T' + 1) (Zn w K a c P') 28 <= (encP (nf w K a c P') (unA (T' + 1) rest)).length ->
      CondC xs w s (nf w K a c P') K xsim T' -> Exists fun N => Exists fun y =>
        N <= 13000 * (encP (nf w K a c P') (unA (T' + 1) rest)).length + 800 /\
        Found.Pnp799.IRuns xs Found.Pnp1194.uq2 N 0 Found.Pnp778.emp 2860 y /\ Found.Owf4.outBit (y 16) = false) /\
    (sp (T' + 1) (Zn w K a c P') 28 <= (encP (nf w K a c P') (unA (T' + 1) rest)).length ->
      (CondC xs w s (nf w K a c P') K xsim T' -> False) -> Exists fun N => Exists fun y =>
        N <= 13000 * (encP (nf w K a c P') (unA (T' + 1) rest)).length + 800 /\
        Found.Pnp799.IRuns xs Found.Pnp1194.uq2 N 0 Found.Pnp778.emp 2860 y /\ Found.Owf4.outBit (y 16) = true) /\
    ((encP (nf w K a c P') (unA (T' + 1) rest)).length < sp (T' + 1) (Zn w K a c P') 28 ->
      Exists fun N => Exists fun y =>
        N <= 13000 * (encP (nf w K a c P') (unA (T' + 1) rest)).length + 800 /\
        Found.Pnp799.IRuns xs Found.Pnp1194.uq2 N 0 Found.Pnp778.emp 2860 y /\ Found.Owf4.outBit (y 16) = true) := by
  have hSn : sumF (nf w K a c P') <= 41 * (encP (nf w K a c P') (unA (T' + 1) rest)).length :=
    Nat.le_trans (sumF_le _) (Found.Pnp1169.costP_le _ _)
  have hpn := Found.Pnp1169.len_le (unA (T' + 1) rest) (nf w K a c P')
  have hB := B8_lin _ _ _ _ hSn hpn (T_le (nf w K a c P') T' rest)
  have hR : 1 + SB2 w K a c (nf w K a c P') (T' + 1) + UT w K a c P' T' + (MT w K a c P' T' + UT w K a c P' T' + 3) <=
      sp (T' + 1) (Zn w K a c P') 28 :=
    Nat.le_trans (Found.Pnp1200.run_le w K a c P' T')
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Found.Pnp1182.sp_ge (T' + 1) (Zn w K a c P') 27))
  refine ⟨fun hge hc => ?_, fun hge hn => ?_, fun hlt => ?_⟩
  · obtain ⟨e, he⟩ := Nat.le.dest hge
    obtain ⟨N, y, b, R, o⟩ := (Found.Pnp1197.diag_pass2 xs w K a c P' T' rest hk s hs hPw xsim hRd e he).1 hc
    refine ⟨N, y, Nat.le_trans b ?_, R, o⟩
    show 1 + SB2 w K a c (nf w K a c P') (T' + 1) + (B8 _ _ _ _ _ 28 + (Kn 28 * sp (T' + 1) (Zn w K a c P') 28 + 2) + (e + 1)) +
      UT w K a c P' T' + (MT w K a c P' T' + UT w K a c P' T' + 3) <= _
    rw [e_pass, Kn28]
    exact pass_sum _ _ e _ _ hR he hB
  · obtain ⟨e, he⟩ := Nat.le.dest hge
    obtain ⟨N, y, b, R, o⟩ := (Found.Pnp1197.diag_pass2 xs w K a c P' T' rest hk s hs hPw xsim hRd e he).2 hn
    refine ⟨N, y, Nat.le_trans b ?_, R, o⟩
    show 1 + SB2 w K a c (nf w K a c P') (T' + 1) + (B8 _ _ _ _ _ 28 + (Kn 28 * sp (T' + 1) (Zn w K a c P') 28 + 2) + (e + 1)) +
      UT w K a c P' T' + (MT w K a c P' T' + UT w K a c P' T' + 3) <= _
    rw [e_pass, Kn28]
    exact pass_sum _ _ e _ _ hR he hB
  · obtain ⟨N, y, b, R, o⟩ := Found.Pnp1196.diag_fail xs w K a c P' T' rest hk hlt
    refine ⟨N, y, Nat.le_trans b ?_, R, o⟩
    rw [Af28, Bf28]
    exact fail_sum _ _ _ (SB2_lin w K a c P' T' rest) hB

end Found.Pnp1201

#print axioms Found.Pnp1201.g_B8
#print axioms Found.Pnp1201.g_pass
#print axioms Found.Pnp1201.g_fail
#print axioms Found.Pnp1201.g_SBn
#print axioms Found.Pnp1201.sumA_le
#print axioms Found.Pnp1201.sumF_le
#print axioms Found.Pnp1201.hdr_le
#print axioms Found.Pnp1201.T_le
#print axioms Found.Pnp1201.B8_mono
#print axioms Found.Pnp1201.e_B8
#print axioms Found.Pnp1201.B8_lin
#print axioms Found.Pnp1201.e_SB
#print axioms Found.Pnp1201.e_SBn
#print axioms Found.Pnp1201.SB2_lin
#print axioms Found.Pnp1201.Af28
#print axioms Found.Pnp1201.Bf28
#print axioms Found.Pnp1201.Kn28
#print axioms Found.Pnp1201.e_pass
#print axioms Found.Pnp1201.e_passn
#print axioms Found.Pnp1201.pass_sum
#print axioms Found.Pnp1201.e_failn
#print axioms Found.Pnp1201.fail_sum
#print axioms Found.Pnp1201.diag_unif

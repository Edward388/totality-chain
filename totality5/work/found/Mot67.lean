/-
  T333 piece Mot67. found/Mot67 -- over a field, a vanishing resultant gives a relation
  u f + v g = 0 with u of length n, v of length m + 1 and (u, v) /= 0 (the converse direction of
  elimination, first half).

  If Res(f, g) = 0, the Sylvester columns have a nonzero kernel vector (Mot65 sing), so the rows
  x^r f (r < n) and x^s g have a nonzero dependency y (Mot66 rowdep): sum_r y_r col_k(r) = 0 for
  every column k. Weighting column k by a^k and summing (dot_comb_zero) gives, at every point a,
  sum_r y_r (row r)(a) = 0 (Mot53 comb_eq, U_eval), and row r at a is f(a) u_r + g(a) w_r (Mot54
  hrow_val). Splitting y = u ++ v at n: sum_r y_r u_r = u(a) (dot_uvec, uvec_ge) and
  sum_r y_r w_r = v(a) (wvec_lt, wvec_ge, dot_pw). Hence f(a) u(a) + g(a) v(a) = 0 for every a
  (res_zero).
    * dot_scal, dot_congr_lt, dot_comb_zero, dot_app, dot_uvec, uvec_ge, wvec_lt, wvec_ge, dot_pw,
      split_n, lcancel, res_zero.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot66

namespace Found.Mot67

open DetChain (add_zero' mul_zero zero_mul')
open Found.Mot1 (Fld)
open Found.Mot53 (evalU pw pows hrow cols res comb_eq U_eval row_len len_cols)
open Found.Mot54 (uvec wvec hrow_val mul_one')
open Found.Mot64 (nz)
open Found.Mot65 (sing)
open Found.Mot66 (dotR dot_congr dot_lin dot_nil dot_zero rowdep)

theorem lcancel : forall n a b : Nat, n + a = n + b -> a = b
  | 0, a, b, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | n + 1, a, b, h => lcancel n a b (Nat.succ.inj ((Nat.succ_add n a).symm.trans (h.trans (Nat.succ_add n b))))

theorem split_n {A : Type} : forall (n : Nat) (y : List A), n <= y.length ->
    Exists fun u : List A => Exists fun v : List A => y = u ++ v /\ u.length = n
  | 0, y, _ => ⟨[], y, rfl, rfl⟩
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, b :: y, h => by
    have ⟨u, v, e, hu⟩ := split_n n y (Nat.le_of_succ_le_succ h)
    exact ⟨b :: u, v, by rw [e]; rfl, congrArg Nat.succ hu⟩

section
variable {R : Type} (F : Fld R)

theorem dot_scal (c0 : R) (y : List R) (c : Nat -> R) : dotR F y (fun r => F.mul c0 (c r)) = F.mul c0 (dotR F y c) := by
  have h := dot_lin F c0 y c (fun _ => F.zero)
  rw [dot_nil, add_zero'] at h
  exact (dot_congr F y _ _ (fun r => (add_zero' F.toCRing _).symm)).trans h

theorem dot_congr_lt : forall (y : List R) (c c' : Nat -> R), (forall r, r < y.length -> c r = c' r) -> dotR F y c = dotR F y c'
  | [], _, _, _ => rfl
  | a :: y, c, c', h => by
    show F.add (F.mul a (c 0)) (dotR F y (DetN.shc c)) = F.add (F.mul a (c' 0)) (dotR F y (DetN.shc c'))
    rw [h 0 (Nat.succ_pos _), dot_congr_lt y (DetN.shc c) (DetN.shc c') (fun r hr => h (r + 1) (Nat.succ_lt_succ hr))]

theorem dot_comb_zero (y : List R) : forall (xs : List R) (cs : List (Nat -> R)), (forall c, c ∈ cs -> dotR F y c = F.zero) ->
    dotR F y (DetN.comb F.toCRing (DetN.zipL xs cs)) = F.zero
  | [], _, _ => dot_nil F y
  | _ :: _, [], _ => dot_nil F y
  | x :: xs, c :: cs, h => by
    show dotR F y (fun r => F.add (F.mul x (c r)) (F.mul F.one (DetN.comb F.toCRing (DetN.zipL xs cs) r))) = F.zero
    rw [dot_lin F x y c (fun r => F.mul F.one (DetN.comb F.toCRing (DetN.zipL xs cs) r)),
      dot_scal F F.one y (DetN.comb F.toCRing (DetN.zipL xs cs)), h c (List.Mem.head _),
      dot_comb_zero y xs cs (fun d hd => h d (List.Mem.tail _ hd)), mul_zero, mul_zero, F.zero_add]

theorem dot_app : forall (u v : List R) (c : Nat -> R),
    dotR F (u ++ v) c = F.add (dotR F u c) (dotR F v (fun r => c (u.length + r)))
  | [], v, c => by
    show dotR F v c = F.add F.zero (dotR F v (fun r => c (0 + r)))
    rw [F.zero_add]
    exact dot_congr F v _ _ (fun r => congrArg c (Nat.zero_add r).symm)
  | b :: u, v, c => by
    show F.add (F.mul b (c 0)) (dotR F (u ++ v) (DetN.shc c)) =
      F.add (F.add (F.mul b (c 0)) (dotR F u (DetN.shc c))) (dotR F v (fun r => c (u.length + 1 + r)))
    rw [dot_app u v (DetN.shc c), F.add_assoc]
    exact congrArg (F.add (F.mul b (c 0))) (congrArg (F.add (dotR F u (DetN.shc c)))
      (dot_congr F v _ _ (fun r => congrArg c (Nat.add_right_comm u.length 1 r).symm)))

theorem dot_uvec (a : R) : forall u : List R, dotR F u (uvec F.toCRing a u.length) = evalU F.toCRing a u
  | [] => rfl
  | b :: u => by
    show F.add (F.mul b F.one) (dotR F u (fun r => F.mul a (uvec F.toCRing a u.length r))) =
      F.add b (F.mul a (evalU F.toCRing a u))
    rw [dot_scal, dot_uvec a u, mul_one']

theorem uvec_ge (a : R) : forall n r : Nat, uvec F.toCRing a n (n + r) = F.zero
  | 0, _ => rfl
  | n + 1, r => by
    rw [Nat.add_right_comm n 1 r]
    show F.mul a (uvec F.toCRing a n (n + r)) = F.zero
    rw [uvec_ge a n r, mul_zero]

theorem wvec_lt (a : R) : forall n r : Nat, r < n -> wvec F.toCRing a n r = F.zero
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _ => rfl
  | n + 1, r + 1, h => wvec_lt a n r (Nat.lt_of_succ_lt_succ h)

theorem wvec_ge (a : R) : forall n s : Nat, wvec F.toCRing a n (n + s) = pw F.toCRing a s
  | 0, s => by
    rw [Nat.zero_add]
    rfl
  | n + 1, s => by
    rw [Nat.add_right_comm n 1 s]
    exact wvec_ge a n s

theorem dot_pw (a : R) : forall v : List R, dotR F v (pw F.toCRing a) = evalU F.toCRing a v
  | [] => rfl
  | b :: v => by
    show F.add (F.mul b F.one) (dotR F v (fun r => F.mul a (pw F.toCRing a r))) = F.add b (F.mul a (evalU F.toCRing a v))
    rw [dot_scal, dot_pw a v, mul_one']

/-- Res(f, g) = 0 gives (u, v) /= 0 with f u + g v = 0 at every point. -/
theorem res_zero (f g : List R) (n m : Nat) (hf : f.length = m + 2) (hgl : g.length = n + 1)
    (h : res F.toCRing f g n (n + (m + 1)) = F.zero) :
    Exists fun u : List R => Exists fun v : List R => u.length = n /\ v.length = m + 1 /\ nz F (u ++ v) /\
      forall a, F.add (F.mul (evalU F.toCRing a f) (evalU F.toCRing a u)) (F.mul (evalU F.toCRing a g) (evalU F.toCRing a v)) = F.zero := by
  have hcl := len_cols F.toCRing f g n (n + (m + 1)) 0
  have ⟨x, hxl, hxnz, hx⟩ := sing F (n + (m + 1)) _ hcl h
  have ⟨y, hyl, hynz, hy⟩ := rowdep F (n + (m + 1)) _ x hcl (hxl.trans hcl) hxnz hx
  have ⟨u, v, e, hu⟩ := split_n n y (by rw [hyl]; exact Nat.le_add_right n (m + 1))
  subst e
  have hv : v.length = m + 1 := by
    rw [DetN.len_app', hu] at hyl
    exact lcancel n _ _ hyl
  refine ⟨u, v, hu, hv, hynz, fun a => ?_⟩
  have z0 := dot_comb_zero F (u ++ v) (pows F.toCRing a 0 (n + (m + 1))) (cols F.toCRing f g n 0 (n + (m + 1))) hy
  have z1 : dotR F (u ++ v) (DetN.comb F.toCRing (DetN.zipL (pows F.toCRing a 0 (n + (m + 1))) (cols F.toCRing f g n 0 (n + (m + 1))))) =
      dotR F (u ++ v) (fun r => evalU F.toCRing a (hrow F.toCRing f g n r)) :=
    dot_congr_lt F (u ++ v) _ _ (fun r hr => by
      rw [comb_eq F.toCRing a f g n (n + (m + 1)) 0 r]
      exact U_eval F.toCRing a _ (n + (m + 1)) (row_len F.toCRing f g n m hf hgl r (Nat.lt_of_lt_of_le hr (Nat.le_of_eq hyl))))
  have z2 : dotR F (u ++ v) (fun r => evalU F.toCRing a (hrow F.toCRing f g n r)) =
      F.add (F.mul (evalU F.toCRing a f) (dotR F (u ++ v) (uvec F.toCRing a n)))
        (F.mul (evalU F.toCRing a g) (dotR F (u ++ v) (wvec F.toCRing a n))) := by
    rw [dot_congr F (u ++ v) (fun r => evalU F.toCRing a (hrow F.toCRing f g n r))
        (fun r => F.add (F.mul (evalU F.toCRing a f) (uvec F.toCRing a n r)) (F.mul (evalU F.toCRing a g) (wvec F.toCRing a n r)))
        (fun r => hrow_val F.toCRing a g n r f),
      dot_lin, dot_scal]
  have hU : dotR F (u ++ v) (uvec F.toCRing a n) = evalU F.toCRing a u := by
    rw [dot_app, dot_congr F v _ (fun _ => F.zero) (fun r => by rw [hu]; exact uvec_ge F a n r), dot_nil, add_zero', <- hu]
    exact dot_uvec F a u
  have hW : dotR F (u ++ v) (wvec F.toCRing a n) = evalU F.toCRing a v := by
    rw [dot_app, dot_zero F u _ (fun r hr => wvec_lt F a n r (by rw [<- hu]; exact hr)), F.zero_add,
      dot_congr F v _ (pw F.toCRing a) (fun r => by rw [hu]; exact wvec_ge F a n r)]
    exact dot_pw F a v
  rw [z1, z2, hU, hW] at z0
  exact z0

end

end Found.Mot67

#print axioms Found.Mot67.lcancel
#print axioms Found.Mot67.split_n
#print axioms Found.Mot67.dot_scal
#print axioms Found.Mot67.dot_congr_lt
#print axioms Found.Mot67.dot_comb_zero
#print axioms Found.Mot67.dot_app
#print axioms Found.Mot67.dot_uvec
#print axioms Found.Mot67.uvec_ge
#print axioms Found.Mot67.wvec_lt
#print axioms Found.Mot67.wvec_ge
#print axioms Found.Mot67.dot_pw
#print axioms Found.Mot67.res_zero

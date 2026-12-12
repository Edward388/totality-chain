/-
  T333 piece Mot66. found/Mot66 -- over a field, if n columns (n rows) are dependent, so are the n
  rows: there is y /= 0 with sum_r y_r c(r) = 0 for every column c (toward Res = 0 giving a
  dependency among the Sylvester rows x^r f, x^s g).

  dotR y c = sum_r y_r c(r). Let sum_k x_k c_k = 0 with x_j /= 0 (nz_split). The other n - 1
  columns, read row by row, give n vectors with n - 1 entries (rowsFrom), dependent by Mot64 dep:
  some y /= 0 has dotR y c = 0 for every column c other than c_j (lc_rows, mem_nth). Then
  0 = dotR y (sum_k x_k c_k) = sum_k x_k dotR y c_k = x_j dotR y c_j (dot_lc, sdot_app), so
  dotR y c_j = 0 too (rowdep).
    * dotR, sdot, nthC, rowsFrom; dot_congr, dot_lin, dot_zero, dot_nil, dot_lc, sdot_app,
      sdot_zero_map, mem_app_l, mem_app_r, mem_app_cases, mem_nth, nz_split, lc_rows, rowdep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot65

namespace Found.Mot66

open DetChain (add_zero' mul_zero zero_mul')
open Found.Mot1 (Fld)
open Found.Mot64 (lc nz split_at dep)
open Found.Mot65 (mul_eq_zero)

theorem mem_app_l {A : Type} (c : A) (Q : List A) : forall P : List A, c ∈ P -> c ∈ P ++ Q
  | [], h => nomatch h
  | _ :: P, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_app_l c Q P h')

theorem mem_app_r {A : Type} (c : A) (Q : List A) : forall P : List A, c ∈ Q -> c ∈ P ++ Q
  | [], h => h
  | _ :: P, h => List.Mem.tail _ (mem_app_r c Q P h)

theorem mem_app_cases {A : Type} (c : A) (Q : List A) : forall P : List A, c ∈ P ++ Q -> c ∈ P \/ c ∈ Q
  | [], h => Or.inr h
  | _ :: P, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_cases c Q P h' with
      | inl a => exact Or.inl (List.Mem.tail _ a)
      | inr b => exact Or.inr b

section
variable {R : Type} (F : Fld R)

/-- sum_r y_r c(r). -/
def dotR : List R -> (Nat -> R) -> R
  | [], _ => F.zero
  | y :: ys, c => F.add (F.mul y (c 0)) (dotR ys (DetN.shc c))

/-- sum_k x_k d_k. -/
def sdot : List R -> List R -> R
  | [], _ => F.zero
  | _ :: _, [] => F.zero
  | x :: xs, d :: ds => F.add (F.mul x d) (sdot xs ds)

/-- The k-th column (zero beyond the list). -/
def nthC : List (Nat -> R) -> Nat -> Nat -> R
  | [], _ => fun _ => F.zero
  | c :: _, 0 => c
  | _ :: L, k + 1 => nthC L k

/-- Rows s, s + 1, ..., s + t - 1 of the columns L, as vectors indexed by the column. -/
def rowsFrom (L : List (Nat -> R)) : Nat -> Nat -> List (Nat -> R)
  | _, 0 => []
  | s, t + 1 => (fun k => nthC F L k s) :: rowsFrom L (s + 1) t

theorem dot_congr : forall (y : List R) (c c' : Nat -> R), (forall r, c r = c' r) -> dotR F y c = dotR F y c'
  | [], _, _, _ => rfl
  | a :: y, c, c', h => by
    show F.add (F.mul a (c 0)) (dotR F y (DetN.shc c)) = F.add (F.mul a (c' 0)) (dotR F y (DetN.shc c'))
    rw [h 0, dot_congr y (DetN.shc c) (DetN.shc c') (fun r => h (r + 1))]

theorem dot_lin (a : R) : forall (y : List R) (c z : Nat -> R),
    dotR F y (fun r => F.add (F.mul a (c r)) (z r)) = F.add (F.mul a (dotR F y c)) (dotR F y z)
  | [], _, _ => by
    show F.zero = F.add (F.mul a F.zero) F.zero
    rw [mul_zero, add_zero']
  | b :: y, c, z => by
    show F.add (F.mul b (F.add (F.mul a (c 0)) (z 0))) (dotR F y (fun r => F.add (F.mul a (c (r + 1))) (z (r + 1)))) =
      F.add (F.mul a (F.add (F.mul b (c 0)) (dotR F y (DetN.shc c)))) (F.add (F.mul b (z 0)) (dotR F y (DetN.shc z)))
    have ih : dotR F y (fun r => F.add (F.mul a (c (r + 1))) (z (r + 1))) =
        F.add (F.mul a (dotR F y (DetN.shc c))) (dotR F y (DetN.shc z)) := dot_lin a y (DetN.shc c) (DetN.shc z)
    rw [ih, F.distrib, F.distrib, <- F.mul_assoc b a, F.mul_comm b a, F.mul_assoc a b]
    exact DetChain.add_mid4 _ _ _ _ _

theorem dot_zero : forall (y : List R) (z : Nat -> R), (forall r, r < y.length -> z r = F.zero) -> dotR F y z = F.zero
  | [], _, _ => rfl
  | a :: y, z, h => by
    show F.add (F.mul a (z 0)) (dotR F y (DetN.shc z)) = F.zero
    rw [h 0 (Nat.succ_pos _), mul_zero, F.zero_add]
    exact dot_zero y (DetN.shc z) (fun r hr => h (r + 1) (Nat.succ_lt_succ hr))

theorem dot_nil : forall y : List R, dotR F y (fun _ => F.zero) = F.zero
  | [] => rfl
  | a :: y => by
    show F.add (F.mul a F.zero) (dotR F y (DetN.shc (fun _ => F.zero))) = F.zero
    rw [mul_zero, F.zero_add]
    exact dot_nil y

theorem dot_lc (y : List R) : forall (x : List R) (cs : List (Nat -> R)),
    dotR F y (lc F x cs) = sdot F x (cs.map (dotR F y))
  | [], _ => dot_nil F y
  | _ :: _, [] => dot_nil F y
  | a :: x, c :: cs => by
    show dotR F y (fun r => F.add (F.mul a (c r)) (lc F x cs r)) =
      F.add (F.mul a (dotR F y c)) (sdot F x (cs.map (dotR F y)))
    rw [dot_lin F a y c (lc F x cs), dot_lc y x cs]

theorem sdot_app (b d : List R) : forall (a e : List R), a.length = e.length ->
    sdot F (a ++ b) (e ++ d) = F.add (sdot F a e) (sdot F b d)
  | [], [], _ => (F.zero_add _).symm
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, u :: e, h => by
    show F.add (F.mul x u) (sdot F (a ++ b) (e ++ d)) = F.add (F.add (F.mul x u) (sdot F a e)) (sdot F b d)
    rw [sdot_app b d a e (Nat.succ.inj h), F.add_assoc]

theorem sdot_zero_map (y : List R) : forall (xs : List R) (L : List (Nat -> R)),
    (forall c, c ∈ L -> dotR F y c = F.zero) -> sdot F xs (L.map (dotR F y)) = F.zero
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, c :: L, h => by
    show F.add (F.mul x (dotR F y c)) (sdot F xs (L.map (dotR F y))) = F.zero
    rw [h c (List.Mem.head _), mul_zero, F.zero_add, sdot_zero_map y xs L (fun d hd => h d (List.Mem.tail _ hd))]

theorem mem_nth (c : Nat -> R) : forall L : List (Nat -> R), c ∈ L -> Exists fun k => k < L.length /\ nthC F L k = c
  | [], h => nomatch h
  | _ :: L, h => by
    cases h with
    | head => exact ⟨0, Nat.succ_pos _, rfl⟩
    | tail _ h' =>
      have ⟨k, hk, e⟩ := mem_nth c L h'
      exact ⟨k + 1, Nat.succ_lt_succ hk, e⟩

theorem nz_split : forall x : List R, nz F x ->
    Exists fun xP => Exists fun xj => Exists fun xQ => x = xP ++ xj :: xQ /\ (xj = F.zero -> False)
  | [], h => nomatch h
  | a :: x, h => by
    cases h with
    | inl h1 => exact ⟨[], a, x, rfl, h1⟩
    | inr h2 =>
      have ⟨xP, xj, xQ, e, hj⟩ := nz_split x h2
      exact ⟨a :: xP, xj, xQ, by rw [e]; rfl, hj⟩

theorem lc_rows (L : List (Nat -> R)) (k : Nat) : forall (y : List R) (s t : Nat), y.length = t ->
    lc F y (rowsFrom F L s t) k = dotR F y (fun r => nthC F L k (s + r))
  | [], _, _, _ => rfl
  | _ :: _, _, 0, h => nomatch h
  | a :: y, s, t + 1, h => by
    show F.add (F.mul a (nthC F L k s)) (lc F y (rowsFrom F L (s + 1) t) k) =
      F.add (F.mul a (nthC F L k (s + 0))) (dotR F y (DetN.shc (fun r => nthC F L k (s + r))))
    rw [lc_rows L k y (s + 1) t (Nat.succ.inj h)]
    exact congrArg (F.add (F.mul a (nthC F L k s)))
      (dot_congr F y _ _ (fun r => congrArg (nthC F L k) (Nat.add_right_comm s 1 r)))

/-- Dependent columns give dependent rows. -/
theorem rowdep (n : Nat) (cs : List (Nat -> R)) (x : List R) (hcl : cs.length = n) (hxl : x.length = n)
    (hnz : nz F x) (hx : forall r, r < n -> lc F x cs r = F.zero) :
    Exists fun y : List R => y.length = n /\ nz F y /\ forall c, c ∈ cs -> dotR F y c = F.zero := by
  have ⟨xP, xj, xQ, ex, hj⟩ := nz_split F x hnz
  subst ex
  have hl1 : cs.length = xP.length + (xj :: xQ).length := by
    rw [hcl, <- hxl, DetN.len_app']
  have ⟨P, B, ecs, hP, hB⟩ := split_at (xj :: xQ) xP cs hl1
  subst ecs
  cases B with
  | nil => nomatch hB
  | cons cj Q =>
    have hQ : Q.length = xQ.length := Nat.succ.inj hB
    have hn : n = (P ++ Q).length + 1 := by
      rw [<- hcl, DetN.len_app', DetN.len_app']
      rfl
    have hrl : (rowsFrom F (P ++ Q) 0 ((P ++ Q).length + 1)).length = (P ++ Q).length + 1 := by
      have t : forall (s t : Nat), (rowsFrom F (P ++ Q) s t).length = t := by
        intro s t
        induction t generalizing s with
        | zero => rfl
        | succ t ih => exact congrArg Nat.succ (ih (s + 1))
      exact t 0 _
    have ⟨y, hyl, hynz, hy0⟩ := dep F (P ++ Q).length _ hrl
    have hyl' : y.length = (P ++ Q).length + 1 := hyl.trans hrl
    have hPQ : forall c, c ∈ P ++ Q -> dotR F y c = F.zero := fun c hc => by
      have ⟨k, hk, e⟩ := mem_nth F c (P ++ Q) hc
      have t := hy0 k hk
      rw [lc_rows F (P ++ Q) k y 0 _ hyl'] at t
      rw [<- e, <- t]
      exact dot_congr F y _ _ (fun r => congrArg (nthC F (P ++ Q) k) (Nat.zero_add r).symm)
    have hz : dotR F y (lc F (xP ++ xj :: xQ) (P ++ cj :: Q)) = F.zero :=
      dot_zero F y _ (fun r hr => hx r (by rw [hn]; rw [hyl'] at hr; exact hr))
    rw [dot_lc, DetN.map_app', sdot_app F _ _ xP _ (hP.symm.trans (DetN.len_map' _ P).symm),
      sdot_zero_map F y xP P (fun c hc => hPQ c (mem_app_l c Q P hc))] at hz
    have hz' : F.add (F.mul xj (dotR F y cj)) (sdot F xQ (Q.map (dotR F y))) = F.zero := by
      rw [F.zero_add] at hz
      exact hz
    rw [sdot_zero_map F y xQ Q (fun c hc => hPQ c (mem_app_r c Q P hc)), add_zero'] at hz'
    have hj0 := mul_eq_zero F _ _ hj hz'
    refine ⟨y, hyl'.trans hn.symm, hynz, fun c hc => ?_⟩
    cases mem_app_cases c _ P hc with
    | inl h1 => exact hPQ c (mem_app_l c Q P h1)
    | inr h2 =>
      cases h2 with
      | head => exact hj0
      | tail _ h3 => exact hPQ c (mem_app_r c Q P h3)

end

end Found.Mot66

#print axioms Found.Mot66.mem_app_l
#print axioms Found.Mot66.mem_app_r
#print axioms Found.Mot66.mem_app_cases
#print axioms Found.Mot66.dot_congr
#print axioms Found.Mot66.dot_lin
#print axioms Found.Mot66.dot_zero
#print axioms Found.Mot66.dot_nil
#print axioms Found.Mot66.dot_lc
#print axioms Found.Mot66.sdot_app
#print axioms Found.Mot66.sdot_zero_map
#print axioms Found.Mot66.mem_nth
#print axioms Found.Mot66.nz_split
#print axioms Found.Mot66.lc_rows
#print axioms Found.Mot66.rowdep

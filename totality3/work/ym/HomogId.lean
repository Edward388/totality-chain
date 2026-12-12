/-
  ym/HomogId — T45, G35b-2 (step B2): identity theorem for homogeneous coefficient functions over an integral domain:
  if hev n c x 1 = hev n d x 1 at n + 1 distinct points x, then c m = d m for every m ≤ n (via LibPoly.allZ_of_roots).
  Lean 4 core only, no axioms.
-/
import ym.Homog
import lib.Poly

namespace HomogId

open DetChain LibRing LibSum Homog LibPoly

variable {R : Type} (K : CRing R)

theorem len_app {A : Type} (a : A) : ∀ l : List A, (l ++ [a]).length = l.length + 1
  | [] => rfl
  | _ :: l => by show (l ++ [a]).length + 1 = l.length + 1 + 1; rw [len_app a l]

theorem len_map_rng (f : Nat → R) : ∀ N, ((rng N).map f).length = N
  | 0 => rfl
  | N + 1 => by
    show ((rng N ++ [N]).map f).length = N + 1
    rw [map_app]
    show ((rng N).map f ++ [f N]).length = N + 1
    rw [len_app]
    rw [len_map_rng f N]

theorem ev_app (a x : R) : ∀ l : List R, ev K (l ++ [a]) x = K.add (ev K l x) (K.mul a (pw K x l.length))
  | [] => by show K.add a (K.mul x K.zero) = K.add K.zero (K.mul a K.one); lib_ring
  | c :: l => by
    show K.add c (K.mul x (ev K (l ++ [a]) x)) = K.add (K.add c (K.mul x (ev K l x))) (K.mul a (K.mul (pw K x l.length) x))
    rw [ev_app a x l]; lib_ring

theorem ev_map_rng (f : Nat → R) (x : R) : ∀ N,
    ev K ((rng N).map f) x = sum (toSemi K) (fun m => K.mul (f m) (pw K x m)) (rng N)
  | 0 => rfl
  | N + 1 => by
    show ev K ((rng N ++ [N]).map f) x = sum (toSemi K) _ (rng N ++ [N])
    rw [map_app, sum_append]
    show ev K ((rng N).map f ++ [f N]) x = K.add _ (K.add (K.mul (f N) (pw K x N)) K.zero)
    rw [ev_app, ev_map_rng f x N, len_map_rng, add_zero']

theorem pw_one : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by show K.mul (pw K K.one n) K.one = K.one; rw [pw_one n, K.one_mul]

theorem allZ_app (a : R) : ∀ l : List R, AllZ K (l ++ [a]) → AllZ K l ∧ a = K.zero
  | [], h => ⟨trivial, h.1⟩
  | _ :: l, h => ⟨⟨h.1, (allZ_app a l h.2).1⟩, (allZ_app a l h.2).2⟩

theorem allZ_map_rng (f : Nat → R) : ∀ N, AllZ K ((rng N).map f) → ∀ m, m < N → f m = K.zero
  | 0, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, h, m, hm => by
    have h' : AllZ K ((rng N).map f ++ [f N]) := by
      have e : (rng (N + 1)).map f = (rng N).map f ++ [f N] := map_app f (rng N) [N]
      rw [← e]; exact h
    obtain ⟨h1, h2⟩ := allZ_app K (f N) _ h'
    cases Nat.lt_or_ge m N with
    | inl hl => exact allZ_map_rng f N h1 m hl
    | inr hg =>
      have : m = N := Nat.le_antisymm (Nat.le_of_lt_succ hm) hg
      rw [this]; exact h2

/-- **identity theorem**: equal values at n + 1 distinct points ⇒ equal coefficients. -/
theorem coeff_eq (hK : NoZD K) (n : Nat) (c d : Nat → R) (pts : List R) (hd : Dist pts) (hl : n + 1 ≤ pts.length)
    (h : ∀ x, x ∈ pts → hev K n c x K.one = hev K n d x K.one) : ∀ m, m < n + 1 → c m = d m := by
  let f : Nat → R := fun m => K.add (c m) (K.neg (d m))
  have hz : AllZ K ((rng (n + 1)).map f) := by
    apply allZ_of_roots K hK pts _ hd (by rw [len_map_rng]; exact hl)
    intro x hx
    rw [ev_map_rng]
    have hx' := h x hx
    unfold hev at hx'
    have ec : sum (toSemi K) (fun m => K.mul (c m) (K.mul (pw K x m) (pw K K.one (n - m)))) (rng (n + 1))
        = sum (toSemi K) (fun m => K.mul (c m) (pw K x m)) (rng (n + 1)) :=
      sum_ext (toSemi K) _ _ (fun m => by show _ = _; rw [pw_one]; lib_ring) _
    have ed : sum (toSemi K) (fun m => K.mul (d m) (K.mul (pw K x m) (pw K K.one (n - m)))) (rng (n + 1))
        = sum (toSemi K) (fun m => K.mul (d m) (pw K x m)) (rng (n + 1)) :=
      sum_ext (toSemi K) _ _ (fun m => by show _ = _; rw [pw_one]; lib_ring) _
    rw [ec, ed] at hx'
    have e : sum (toSemi K) (fun m => K.mul (f m) (pw K x m)) (rng (n + 1))
        = K.add (sum (toSemi K) (fun m => K.mul (c m) (pw K x m)) (rng (n + 1)))
            (K.neg (sum (toSemi K) (fun m => K.mul (d m) (pw K x m)) (rng (n + 1)))) := by
      rw [show K.neg (sum (toSemi K) (fun m => K.mul (d m) (pw K x m)) (rng (n + 1)))
          = sum (toSemi K) (fun m => K.neg (K.mul (d m) (pw K x m))) (rng (n + 1)) from (sum_neg K _ _).symm]
      rw [← Homog.sum_addK]
      exact sum_ext (toSemi K) _ _ (fun m => by show K.mul (K.add (c m) (K.neg (d m))) (pw K x m) = _; lib_ring) _
    rw [e, hx', K.add_neg]
  intro m hm
  have z := allZ_map_rng K f (n + 1) hz m hm
  have : c m = K.add (K.add (c m) (K.neg (d m))) (d m) := by lib_ring
  rw [this]; show K.add (f m) (d m) = d m; rw [z, K.zero_add]

/-- the identity theorem as a property of (n, points) -/
def IdThm (n : Nat) (pts : List R) : Prop :=
  ∀ c d : Nat → R, (∀ x, x ∈ pts → hev K n c x K.one = hev K n d x K.one) → ∀ m, m < n + 1 → c m = d m

theorem idThm_of_noZD (hK : NoZD K) (n : Nat) (pts : List R) (hd : Dist pts) (hl : n + 1 ≤ pts.length) : IdThm K n pts :=
  fun c d h => coeff_eq K hK n c d pts hd hl h

theorem add_sub_le : ∀ {k n : Nat}, k < n + 1 → k + (n - k) = n
  | 0, n, _ => by show 0 + n = n; lib_nat
  | k + 1, 0, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero k)
  | k + 1, n + 1, h => by
    rw [ss]
    have := add_sub_le (Nat.lt_of_succ_lt_succ h)
    rw [show k + 1 + (n - k) = k + (n - k) + 1 by lib_nat, this]

/-- the degree-n representation matrix: Mat A n m k = coefficient m of column k -/
def Mat (A : M2 R) (n m k : Nat) : R := col K A k (n - k) m

theorem hev_Mat (A : M2 R) (n k : Nat) (hk : k < n + 1) (X Y : R) :
    hev K n (fun m => Mat K A n m k) X Y = K.mul (pw K (l1 K A X Y) k) (pw K (l2 K A X Y) (n - k)) := by
  have h := hev_col K k (n - k) A.p1 A.q1 A.p2 A.q2 X Y
  rw [add_sub_le hk] at h
  exact h

/-- linearity of hev in the coefficients -/
theorem hev_lin (n : Nat) (a : Nat → R) (e : Nat → Nat → R) (js : List Nat) (X Y : R) :
    hev K n (fun m => sum (toSemi K) (fun j => K.mul (a j) (e j m)) js) X Y
      = sum (toSemi K) (fun j => K.mul (a j) (hev K n (e j) X Y)) js := by
  unfold hev
  have s1 : sum (toSemi K) (fun m => K.mul (sum (toSemi K) (fun j => K.mul (a j) (e j m)) js)
        (K.mul (pw K X m) (pw K Y (n - m)))) (rng (n + 1))
      = sum (toSemi K) (fun m => sum (toSemi K) (fun j => K.mul (a j) (K.mul (e j m) (K.mul (pw K X m) (pw K Y (n - m))))) js)
        (rng (n + 1)) := by
    apply sum_ext; intro m
    rw [Homog.sum_mulK]
    apply sum_ext; intro j
    show K.mul (K.mul (a j) (e j m)) _ = _; lib_ring
  show sum (toSemi K) (fun m => K.mul (sum (toSemi K) (fun j => K.mul (a j) (e j m)) js)
        (K.mul (pw K X m) (pw K Y (n - m)))) (rng (n + 1)) = _
  rw [s1, sum_swap (toSemi K)]
  apply sum_ext; intro j
  exact (mul_sum (toSemi K) (a j) _ _).symm

/-- **multiplicativity of the representation matrices**: Mat(A∘B) = Mat(B)·Mat(A) (coefficientwise), over an
  integral domain with n + 1 distinct points. -/
theorem mat_comp (n : Nat) (pts : List R) (hI : IdThm K n pts)
    (A B : M2 R) (k : Nat) (hk : k < n + 1) :
    ∀ m, m < n + 1 → Mat K (comp K A B) n m k
      = sum (toSemi K) (fun j => K.mul (Mat K A n j k) (Mat K B n m j)) (rng (n + 1)) := by
  apply hI
  intro x _
  rw [hev_lin]
  have c := hev_comp K A B k (n - k) x K.one
  rw [add_sub_le hk] at c
  show hev K n (col K (comp K A B) k (n - k)) x K.one = _
  rw [c]
  show sum (toSemi K) (fun j => K.mul (Mat K A n j k) (K.mul (pw K (l1 K B x K.one) j) (pw K (l2 K B x K.one) (n - j))))
    (rng (n + 1)) = _
  apply sum_ext_mem; intro j hj
  rw [← hev_Mat K B n j (LibBinom.mem_rng hj)]

end HomogId

#print axioms HomogId.ev_map_rng
#print axioms HomogId.allZ_map_rng
#print axioms HomogId.coeff_eq
#print axioms HomogId.idThm_of_noZD
#print axioms HomogId.hev_Mat
#print axioms HomogId.hev_lin
#print axioms HomogId.mat_comp

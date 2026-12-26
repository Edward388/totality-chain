/-
  ym/RectStokes — T45, CL1-b: the exact lattice Stokes identity for unit quaternions, with signs on the plaquettes.
  For links a i j (from (i,j) to (i+1,j)) and b i j (from (i,j) to (i,j+1)) and signs s i j with s² = 1:
    Fa q n t        q is the product of n unit quaternions with total defect t;  fa_mul, fa_conj: products and conjugates
    strip, rect     **the loop round the m × n rectangle, times all signs, is a product of m n conjugates of the signed plaquettes**
    rect_df         **its defect is at most m n times the sum of the defects of the signed plaquettes**
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.SheetSum

namespace RectStokes

open YMChain QBinom UVRec TwistGap SheetSum
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R)

/-! ## quaternion rules -/

theorem qm_assoc (a b c : H4 R) : qm K (qm K a b) c = qm K a (qm K b c) := by
  apply h4_ext <;>
  · cases a with | mk a0 av =>
    cases av
    cases b with | mk b0 bv =>
    cases bv
    cases c with | mk c0 cv =>
    cases cv
    dsimp only [qm, dot, cr, ad, sc]
    lib_ring

theorem one_qm (a : H4 R) : qm K (qo K) a = a := by
  apply h4_ext <;>
  · cases a with | mk a0 av =>
    cases av
    dsimp only [qm, qo, dot, cr, ad, sc]
    lib_ring

theorem qm_one (a : H4 R) : qm K a (qo K) = a := by
  apply h4_ext <;>
  · cases a with | mk a0 av =>
    cases av
    dsimp only [qm, qo, dot, cr, ad, sc]
    lib_ring

theorem qc_qm (a b : H4 R) : qc K (qm K a b) = qm K (qc K b) (qc K a) := by
  apply h4_ext <;>
  · cases a with | mk a0 av =>
    cases av
    cases b with | mk b0 bv =>
    cases bv
    dsimp only [qm, qc, ng, dot, cr, ad, sc]
    lib_ring

/-- multiplication by a number -/
def qs (e : R) (a : H4 R) : H4 R := ⟨K.mul e a.w, sc K e a.v⟩

theorem qs_l (e : R) (a b : H4 R) : qm K (qs K e a) b = qs K e (qm K a b) := by
  apply h4_ext <;>
  · cases a with | mk a0 av =>
    cases av
    cases b with | mk b0 bv =>
    cases bv
    dsimp only [qm, qs, dot, cr, ad, sc]
    lib_ring

theorem qs_r (e : R) (a b : H4 R) : qm K a (qs K e b) = qs K e (qm K a b) := by
  apply h4_ext <;>
  · cases a with | mk a0 av =>
    cases av
    cases b with | mk b0 bv =>
    cases bv
    dsimp only [qm, qs, dot, cr, ad, sc]
    lib_ring

theorem qs_qs (e f : R) (a : H4 R) : qs K e (qs K f a) = qs K (K.mul e f) a := by
  apply h4_ext <;>
  · cases a with | mk a0 av =>
    cases av
    dsimp only [qs, sc]
    lib_ring

theorem qs_one (a : H4 R) : qs K K.one a = a := by
  apply h4_ext <;>
  · cases a with | mk a0 av =>
    cases av
    dsimp only [qs, sc]
    lib_ring

theorem qn_qs (e : R) (a : H4 R) : qn K (qs K e a) = K.mul (K.mul e e) (qn K a) := by
  cases a with | mk a0 av =>
  cases av
  dsimp only [qs, qn, nr, dot, sc]
  lib_ring

theorem qn_qc (a : H4 R) : qn K (qc K a) = qn K a := by
  cases a with | mk a0 av =>
  cases av
  dsimp only [qc, qn, nr, dot, ng]
  lib_ring

theorem inv_l (a : H4 R) (h : qn K a = K.one) : qm K (qc K a) a = qo K := by
  have e : qm K (qc K a) a = qs K (qn K a) (qo K) := by
    apply h4_ext <;>
    · cases a with | mk a0 av =>
      cases av
      dsimp only [qm, qc, qs, qn, qo, nr, ng, dot, cr, ad, sc]
      lib_ring
  rw [e, h, qs_one]

theorem inv_r (a : H4 R) (h : qn K a = K.one) : qm K a (qc K a) = qo K := by
  have e : qm K a (qc K a) = qs K (qn K a) (qo K) := by
    apply h4_ext <;>
    · cases a with | mk a0 av =>
      cases av
      dsimp only [qm, qc, qs, qn, qo, nr, ng, dot, cr, ad, sc]
      lib_ring
  rw [e, h, qs_one]

/-- g* (g x) = x for unit g -/
theorem can (g x : H4 R) (h : qn K g = K.one) : qm K (qc K g) (qm K g x) = x := by
  rw [← qm_assoc, inv_l K g h, one_qm]

theorem un_mul (a b : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) : qn K (qm K a b) = K.one := by
  rw [qn_mul, ha, hb, K.one_mul]

/-! ## products of n unit quaternions with total defect t -/

def Fa (q : H4 R) (n : Nat) (t : R) : Prop := ∃ l : List (H4 R), (∀ x, x ∈ l → qn K x = K.one) ∧ l.length = n ∧ prd K l = q ∧ sdf K l = t

theorem fa_nil : Fa K (qo K) 0 K.zero := ⟨[], (fun _ h => nomatch h), rfl, rfl, rfl⟩

theorem fa_one (q : H4 R) (h : qn K q = K.one) : Fa K q 1 (df K q) := ⟨[q], (fun x hx => by
  cases hx with
  | head => exact h
  | tail _ h' => exact nomatch h'), rfl, one_qm K q, K.zero_add _⟩

theorem prd_app (l : List (H4 R)) : ∀ l' : List (H4 R), prd K (l' ++ l) = qm K (prd K l) (prd K l')
  | [] => (qm_one K _).symm
  | y :: l' => by
    show qm K (prd K (l' ++ l)) y = qm K (prd K l) (qm K (prd K l') y)
    rw [prd_app l l', qm_assoc]

theorem sdf_app (l : List (H4 R)) : ∀ l' : List (H4 R), sdf K (l' ++ l) = K.add (sdf K l) (sdf K l')
  | [] => by
    show sdf K l = K.add (sdf K l) K.zero
    lib_ring
  | y :: l' => by
    show K.add (sdf K (l' ++ l)) (df K y) = K.add (sdf K l) (K.add (sdf K l') (df K y))
    rw [sdf_app l l', K.add_assoc]

theorem un_app (l : List (H4 R)) (h : ∀ x, x ∈ l → qn K x = K.one) : ∀ l' : List (H4 R), (∀ x, x ∈ l' → qn K x = K.one) → ∀ x, x ∈ l' ++ l → qn K x = K.one
  | [], _, x, hx => h x hx
  | y :: l', h', x, hx => by
    cases hx with
    | head => exact h' _ (List.Mem.head _)
    | tail _ hx' => exact un_app l h l' (fun z hz => h' z (List.Mem.tail _ hz)) x hx'

theorem len_app (l : List (H4 R)) : ∀ l' : List (H4 R), (l' ++ l).length = l.length + l'.length
  | [] => rfl
  | _ :: l' => congrArg Nat.succ (len_app l l')

theorem fa_mul (q q' : H4 R) (n n' : Nat) (t t' : R) (h : Fa K q n t) (h' : Fa K q' n' t') : Fa K (qm K q q') (n + n') (K.add t t') := by
  obtain ⟨l, hu, hn, hp, hs⟩ := h
  obtain ⟨l', hu', hn', hp', hs'⟩ := h'
  exact ⟨l' ++ l, un_app K l hu l' hu', by rw [len_app, hn, hn'], by rw [prd_app, hp, hp'], by rw [sdf_app, hs, hs']⟩

def cj (g q : H4 R) : H4 R := qm K (qm K g q) (qc K g)

theorem cj_un (g q : H4 R) (hg : qn K g = K.one) (hq : qn K q = K.one) : qn K (cj K g q) = K.one :=
  un_mul K _ _ (un_mul K _ _ hg hq) (by rw [qn_qc, hg])

theorem cj_mul (g q q' : H4 R) (hg : qn K g = K.one) : qm K (cj K g q) (cj K g q') = cj K g (qm K q q') := by
  unfold cj
  repeat rw [qm_assoc]
  rw [can K g _ hg]

theorem fa_conj_l (g : H4 R) (hg : qn K g = K.one) : ∀ l : List (H4 R), (∀ x, x ∈ l → qn K x = K.one) → Fa K (cj K g (prd K l)) l.length (sdf K l)
  | [], _ => by
    have e : cj K g (qo K) = qo K := by
      unfold cj
      rw [qm_one, inv_r K g hg]
    show Fa K (cj K g (qo K)) 0 K.zero
    rw [e]
    exact fa_nil K
  | y :: l, h => by
    have i := fa_conj_l g hg l (fun x hx => h x (List.Mem.tail _ hx))
    have y1 := h y (List.Mem.head _)
    have o := fa_one K (cj K g y) (cj_un K g y hg y1)
    have m := fa_mul K _ _ _ _ _ _ i o
    rw [cj_mul K g _ _ hg, show df K (cj K g y) = df K y from df_conj K g y hg] at m
    exact m

theorem fa_conj (g q : H4 R) (n : Nat) (t : R) (hg : qn K g = K.one) (h : Fa K q n t) : Fa K (cj K g q) n t := by
  obtain ⟨l, hu, hn, hp, hs⟩ := h
  have r := fa_conj_l K g hg l hu
  rw [hn, hp, hs] at r
  exact r

/-! ## the rectangle -/

section
variable (a b : Nat → Nat → H4 R) (s : Nat → Nat → R)

/-- the path of m links a from (0, j) -/
def pa (j : Nat) : Nat → H4 R
  | 0 => qo K
  | m + 1 => qm K (pa j m) (a m j)

/-- the path of n links b from (i, 0) -/
def pb (i : Nat) : Nat → H4 R
  | 0 => qo K
  | n + 1 => qm K (pb i n) (b i n)

/-- the signed plaquette at (i, j) -/
def pq (i j : Nat) : H4 R := qs K (s i j) (qm K (qm K (qm K (a i j) (b (i + 1) j)) (qc K (a i (j + 1)))) (qc K (b i j)))

/-- the product of the signs and the sum of the defects over a column and over the rectangle -/
def sg1 (i : Nat) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul (sg1 i n) (s i n)
def sg2 (n : Nat) : Nat → R
  | 0 => K.one
  | m + 1 => K.mul (sg1 K s m n) (sg2 n m)
def sd1 (i : Nat) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sd1 i n) (df K (pq K a b s i n))
def sd2 (n : Nat) : Nat → R
  | 0 => K.zero
  | m + 1 => K.add (sd1 K a b s m n) (sd2 n m)

/-- the loop round the m × n rectangle -/
def lp (m n : Nat) : H4 R := qm K (qm K (qm K (pa K a 0 m) (pb K b m n)) (qc K (pa K a n m))) (qc K (pb K b 0 n))

/-- the loop round the column i of height n -/
def col (i n : Nat) : H4 R := qm K (qm K (qm K (a i 0) (pb K b (i + 1) n)) (qc K (a i n))) (qc K (pb K b i n))

variable (ha : ∀ i j, qn K (a i j) = K.one) (hb : ∀ i j, qn K (b i j) = K.one) (hs : ∀ i j, K.mul (s i j) (s i j) = K.one)

theorem qo_un : qn K (qo K) = K.one := by
  dsimp only [qo, qn, nr, dot]
  lib_ring

include ha in
theorem pa_un (j : Nat) : ∀ m, qn K (pa K a j m) = K.one
  | 0 => qo_un K
  | m + 1 => un_mul K _ _ (pa_un j m) (ha m j)

include hb in
theorem pb_un (i : Nat) : ∀ n, qn K (pb K b i n) = K.one
  | 0 => qo_un K
  | n + 1 => un_mul K _ _ (pb_un i n) (hb i n)

include ha hb hs in
theorem pq_un (i j : Nat) : qn K (pq K a b s i j) = K.one := by
  unfold pq
  rw [qn_qs, hs, un_mul K _ _ (un_mul K _ _ (un_mul K _ _ (ha _ _) (hb _ _)) (by rw [qn_qc, ha])) (by rw [qn_qc, hb]), K.one_mul]

include ha hb hs in
theorem strip (i : Nat) : ∀ n, Fa K (qs K (sg1 K s i n) (col K a b i n)) n (sd1 K a b s i n)
  | 0 => by
    have e : col K a b i 0 = qo K := by
      show qm K (qm K (qm K (a i 0) (qo K)) (qc K (a i 0))) (qc K (qo K)) = qo K
      rw [qm_one, inv_r K _ (ha i 0), one_qm]
      apply h4_ext <;>
      first
      | rfl
      | (dsimp only [qc, qo, ng]; lib_ring)
    show Fa K (qs K K.one (col K a b i 0)) 0 K.zero
    rw [e, qs_one]
    exact fa_nil K
  | n + 1 => by
    have i1 := strip i n
    have o := fa_conj K (pb K b i n) _ _ _ (pb_un K b hb i n) (fa_one K _ (pq_un K a b s ha hb hs i n))
    have m := fa_mul K _ _ _ _ _ _ i1 o
    have e : qm K (qs K (sg1 K s i n) (col K a b i n)) (cj K (pb K b i n) (pq K a b s i n)) = qs K (sg1 K s i (n + 1)) (col K a b i (n + 1)) := by
      unfold cj pq
      rw [qs_r, qs_l, qs_l, qs_r, qs_qs]
      refine congrArg (qs K (K.mul (sg1 K s i n) (s i n))) ?_
      show qm K (col K a b i n) _ = qm K (qm K (qm K (a i 0) (qm K (pb K b (i + 1) n) (b (i + 1) n))) (qc K (a i (n + 1)))) (qc K (qm K (pb K b i n) (b i n)))
      unfold col
      rw [qc_qm]
      repeat rw [qm_assoc]
      rw [can K _ _ (pb_un K b hb i n), can K _ _ (ha i n)]
    rw [e] at m
    exact m

include ha hb hs in
/-- **the loop round the rectangle is a product of conjugates of the signed plaquettes** -/
theorem rect (n : Nat) : ∀ m, Fa K (qs K (sg2 K s n m) (lp K a b m n)) (m * n) (sd2 K a b s n m)
  | 0 => by
    have e : lp K a b 0 n = qo K := by
      show qm K (qm K (qm K (qo K) (pb K b 0 n)) (qc K (qo K))) (qc K (pb K b 0 n)) = qo K
      have c : qc K (qo K) = qo K := by
        apply h4_ext <;>
        first
        | rfl
        | (dsimp only [qc, qo, ng]; lib_ring)
      rw [c, qm_one, one_qm, inv_r K _ (pb_un K b hb 0 n)]
    show Fa K (qs K K.one (lp K a b 0 n)) (0 * n) K.zero
    rw [e, qs_one, Nat.zero_mul]
    exact fa_nil K
  | m + 1 => by
    have i1 := rect n m
    have o := fa_conj K (pa K a 0 m) _ _ _ (pa_un K a ha 0 m) (strip K a b s ha hb hs m n)
    have t := fa_mul K _ _ _ _ _ _ o i1
    have e : qm K (cj K (pa K a 0 m) (qs K (sg1 K s m n) (col K a b m n))) (qs K (sg2 K s n m) (lp K a b m n)) = qs K (sg2 K s n (m + 1)) (lp K a b (m + 1) n) := by
      unfold cj
      rw [qs_r, qs_r, qs_l, qs_l, qs_qs, K.mul_comm (sg2 K s n m)]
      refine congrArg (qs K (K.mul (sg1 K s m n) (sg2 K s n m))) ?_
      show _ = qm K (qm K (qm K (qm K (pa K a 0 m) (a m 0)) (pb K b (m + 1) n)) (qc K (qm K (pa K a n m) (a m n)))) (qc K (pb K b 0 n))
      unfold col lp
      rw [qc_qm]
      repeat rw [qm_assoc]
      rw [can K _ _ (pa_un K a ha 0 m), can K _ _ (pb_un K b hb m n)]
    rw [e] at t
    rw [show (m + 1) * n = n + m * n from by lib_nat]
    exact t

variable (O : ORing K)

include ha hb hs in
/-- **the defect of the signed loop is at most the area times the action inside** -/
theorem rect_df (m n : Nat) : O.le (df K (qs K (sg2 K s n m) (lp K a b m n))) (K.mul (cN K (m * n)) (sd2 K a b s n m)) := by
  obtain ⟨l, hu, hn, hp, ht⟩ := rect K a b s ha hb hs n m
  rw [← hn, ← hp, ← ht]
  exact sheet K O l hu

end

end RectStokes

#print axioms RectStokes.strip
#print axioms RectStokes.rect
#print axioms RectStokes.rect_df

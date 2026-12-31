/-
  lib/acc/AccW5Lit.lean — T46 shared library, P vs NP cell 5' (round 1533, S5-d route P3b). Literal projections of
  width-5 reachability. A layered graph whose layer l reads one input bit w l, with edge bit a -> b equal to
  E l (w l) a b, is a projection in the sense of LibAccW5Sub.xP onto the dual-rail inputs dr w (dr w (2 j) = w j,
  dr w (2 j + 1) = !w j): each edge bit is the constant E l false a b when it does not depend on w l, else the input
  2 l (literal) or 2 l + 1 (negated literal) (cstL, cvL, ixL, lit_ok). Two instances:
    cnt_w5: the mod-4 counter (layer i reads x i, state s -> s or s + 1 mod 4) gives rch X n 0 b = [b = count mod 4];
    ip_comp, cnt_comp: with LibAccW5Sub.sub_compAcc, a CompG (AccG M) circuit for W5-STCONN gives circuits of the
    same depth and at most as many wires for inner product mod 2 on 2 (m + 2) pairs (4 (2 m + 4) dual-rail inputs)
    and for count mod 4 of m + 2 bits (2 (m + 2) dual-rail inputs).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Ip
import lib.acc.AccW5Sub
namespace LibAccW5Lit
set_option autoImplicit false
open LibMod (md dv md_unique)
open LibAccDepGen (Lay)
open LibAccW5Reach (orN ed rch orN_congr)
open LibAccW5Par (strip lastK okC)
open LibAccW5Split (len wC bI)
open LibAccW5SplitG (upG CompG gok AccG)
open LibAccW5Sub (xP sub_compAcc)
open LibAccW5Ip (dec25 dec5 Ex Ey ipb pv w5_ip)

/-- dual-rail inputs: z (2 j) = w j, z (2 j + 1) = !w j. -/
def dr (w : Nat → Bool) (j : Nat) : Bool := cond (Nat.beq (md 2 j) 0) (w (dv 2 j)) (!(w (dv 2 j)))

def bEq (e f : Bool) : Bool := cond e f (!f)

def cstL (E : Nat → Bool → Nat → Nat → Bool) (t : Nat) : Bool :=
  bEq (E (dv 25 t) false (dv 5 (md 25 t)) (md 5 (md 25 t))) (E (dv 25 t) true (dv 5 (md 25 t)) (md 5 (md 25 t)))

def cvL (E : Nat → Bool → Nat → Nat → Bool) (t : Nat) : Bool := E (dv 25 t) false (dv 5 (md 25 t)) (md 5 (md 25 t))

def ixL (E : Nat → Bool → Nat → Nat → Bool) (t : Nat) : Nat :=
  cond (E (dv 25 t) true (dv 5 (md 25 t)) (md 5 (md 25 t))) (2 * dv 25 t) (2 * dv 25 t + 1)

theorem dr_cond (w : Nat → Bool) (j : Nat) (e : Bool) : dr w (cond e (2 * j) (2 * j + 1)) = cond e (w j) (!(w j)) := by
  cases e
  · have h2 : md 2 (2 * j + 1) = 1 ∧ dv 2 (2 * j + 1) = j := md_unique (Nat.lt_succ_self 1) rfl
    show cond (Nat.beq (md 2 (2 * j + 1)) 0) (w (dv 2 (2 * j + 1))) (!(w (dv 2 (2 * j + 1)))) = !(w j)
    rw [h2.1, h2.2]
    rfl
  · have h2 : md 2 (2 * j) = 0 ∧ dv 2 (2 * j) = j := md_unique (Nat.zero_lt_succ 1) rfl
    show cond (Nat.beq (md 2 (2 * j)) 0) (w (dv 2 (2 * j))) (!(w (dv 2 (2 * j)))) = w j
    rw [h2.1, h2.2]
    rfl

/-- **lit_ok**: the literal projection reproduces every edge bit. -/
theorem lit_ok (E : Nat → Bool → Nat → Nat → Bool) (w : Nat → Bool) (l a b : Nat) (ha : a < 5) (hb : b < 5) :
    ed (xP (cstL E) (cvL E) (ixL E) (dr w)) l a b = E l (w l) a b := by
  show xP (cstL E) (cvL E) (ixL E) (dr w) (25 * l + 5 * a + b) = E l (w l) a b
  unfold xP cstL cvL ixL
  rw [(dec25 l a b ha hb).2, (dec25 l a b ha hb).1, (dec5 a b hb).1, (dec5 a b hb).2, dr_cond]
  cases hx : w l <;> cases h1 : E l true a b <;> cases h0 : E l false a b <;> rfl

theorem dv25_lt (t L : Nat) (h : t < 25 * L) : dv 25 t < L := by
  cases Nat.lt_or_ge (dv 25 t) L with
  | inl hl => exact hl
  | inr hg =>
    have e : t = 25 * dv 25 t + md 25 t := LibMod.spec 25 t
    have h1 : 25 * L ≤ t := by
      rw [e]
      exact Nat.le_trans (Nat.mul_le_mul_left 25 hg) (Nat.le_add_right _ _)
    exact absurd (Nat.lt_of_lt_of_le h h1) (Nat.lt_irrefl t)

theorem ixL_lt (E : Nat → Bool → Nat → Nat → Bool) (L t : Nat) (ht : t < 25 * L) : ixL E t < 2 * L := by
  have h := dv25_lt t L ht
  unfold ixL
  cases E (dv 25 t) true (dv 5 (md 25 t)) (md 5 (md 25 t))
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.mul_le_mul_left 2 h)
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)) (Nat.mul_le_mul_left 2 h)

/-- **lit_comp**: a CompG (AccG M) circuit for W5-STCONN on L + 2 layers gives a circuit on the 2 (L + 2) dual-rail
    inputs of any one-bit-per-layer graph E, with the same depth and at most as many wires. -/
theorem lit_comp (M : Nat) (hM : 0 < M) (L D W : Nat) (hC : CompG (AccG M) (L + 2) D W)
    (E : Nat → Bool → Nat → Nat → Bool) :
    ∃ C : List (Lay × Nat), okC (2 * (L + 2)) C ∧ lastK (2 * (L + 2)) C = 25 ∧ len C ≤ D ∧ wC C ≤ W ∧
      gok (AccG M) C ∧ ∀ (w : Nat → Bool) (c d : Nat), c < 5 → d < 5 →
        upG (strip C) (fun j => bI (dr w j)) (5 * c + d) = bI (rch (xP (cstL E) (cvL E) (ixL E) (dr w)) (L + 2) c d) :=
  match sub_compAcc M hM L D W (2 * (L + 2)) (Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ _)) hC (cstL E)
    (cvL E) (ixL E) (fun t ht _ => ixL_lt E (L + 2) t ht) with
  | ⟨C, h1, h2, h3, h4, h5, h6⟩ => ⟨C, h1, h2, h3, h4, h5, fun w c d hc hd => h6 (dr w) c d hc hd⟩

/-- the reachability of a literal projection is the reachability of the graph E w. -/
theorem lit_rch (E : Nat → Bool → Nat → Nat → Bool) (w : Nat → Bool) (X : Nat → Bool)
    (hX : ∀ l a b, a < 5 → b < 5 → ed X l a b = E l (w l) a b) : ∀ n c d, d < 5 →
    rch (xP (cstL E) (cvL E) (ixL E) (dr w)) n c d = rch X n c d
  | 0, _, _, _ => rfl
  | n + 1, c, d, hd => by
    show orN (fun e => rch (xP (cstL E) (cvL E) (ixL E) (dr w)) n c e && ed (xP (cstL E) (cvL E) (ixL E) (dr w)) n e d) 5
      = orN (fun e => rch X n c e && ed X n e d) 5
    exact orN_congr _ _ 5 (fun e he => by rw [lit_rch E w X hX n c e he, lit_ok E w n e d he hd, hX n e d he hd])

/-- the mod-4 counter: one step of the count. -/
def nx : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | k + 4 => k + 4

def st (q : Nat) (u : Bool) : Nat := cond u (nx q) q

def cnt4 (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => st (cnt4 x n) (x n)

/-- the counter layer: s -> s when u is false, s -> s + 1 (mod 4) when it is true, for s < 4. -/
def Ec (u : Bool) (a b : Nat) : Bool :=
  (Nat.beq a 0 && Nat.beq b 0 && !u) || (Nat.beq a 0 && Nat.beq b 1 && u) ||
  (Nat.beq a 1 && Nat.beq b 1 && !u) || (Nat.beq a 1 && Nat.beq b 2 && u) ||
  (Nat.beq a 2 && Nat.beq b 2 && !u) || (Nat.beq a 2 && Nat.beq b 3 && u) ||
  (Nat.beq a 3 && Nat.beq b 3 && !u) || (Nat.beq a 3 && Nat.beq b 0 && u)

theorem cnt_lt (x : Nat → Bool) : ∀ n, cnt4 x n < 4
  | 0 => Nat.zero_lt_succ 3
  | n + 1 => by
    have h := cnt_lt x n
    show st (cnt4 x n) (x n) < 4
    generalize cnt4 x n = q at h
    match q, h with
    | 0, _ => cases x n <;> decide
    | 1, _ => cases x n <;> decide
    | 2, _ => cases x n <;> decide
    | 3, _ => cases x n <;> decide
    | k + 4, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 k))

theorem cnt_step (q : Nat) (hq : q < 4) (u : Bool) : ∀ b,
    orN (fun c => Nat.beq c q && Ec u c b) 5 = Nat.beq b (st q u) := by
  match q, hq with
  | 0, _ => intro b; match b with
    | 0 => cases u <;> rfl
    | 1 => cases u <;> rfl
    | 2 => cases u <;> rfl
    | 3 => cases u <;> rfl
    | 4 => cases u <;> rfl
    | _ + 5 => cases u <;> rfl
  | 1, _ => intro b; match b with
    | 0 => cases u <;> rfl
    | 1 => cases u <;> rfl
    | 2 => cases u <;> rfl
    | 3 => cases u <;> rfl
    | 4 => cases u <;> rfl
    | _ + 5 => cases u <;> rfl
  | 2, _ => intro b; match b with
    | 0 => cases u <;> rfl
    | 1 => cases u <;> rfl
    | 2 => cases u <;> rfl
    | 3 => cases u <;> rfl
    | 4 => cases u <;> rfl
    | _ + 5 => cases u <;> rfl
  | 3, _ => intro b; match b with
    | 0 => cases u <;> rfl
    | 1 => cases u <;> rfl
    | 2 => cases u <;> rfl
    | 3 => cases u <;> rfl
    | 4 => cases u <;> rfl
    | _ + 5 => cases u <;> rfl
  | k + 4, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 4 k))

/-- **cnt_w5**: the counter graph reaches b from 0 after n layers exactly when b is the count of x mod 4. -/
theorem cnt_w5 (x X : Nat → Bool) (hX : ∀ i a b, a < 5 → b < 5 → ed X i a b = Ec (x i) a b) :
    ∀ n b, b < 5 → rch X n 0 b = Nat.beq b (cnt4 x n)
  | 0, b, _ => by cases b <;> rfl
  | n + 1, b, hb => by
    show orN (fun c => rch X n 0 c && ed X n c b) 5 = Nat.beq b (st (cnt4 x n) (x n))
    rw [orN_congr _ (fun c => Nat.beq c (cnt4 x n) && Ec (x n) c b) 5
      (fun c hc => by rw [cnt_w5 x X hX n c hc, hX n c b hc hb])]
    exact cnt_step _ (cnt_lt x n) _ b

/-- **cnt_comp**: count mod 4 of m + 2 bits inherits every CompG (AccG M) circuit of W5-STCONN on m + 2 layers. -/
theorem cnt_comp (M : Nat) (hM : 0 < M) (m D W : Nat) (hC : CompG (AccG M) (m + 2) D W) :
    ∃ C : List (Lay × Nat), okC (2 * (m + 2)) C ∧ lastK (2 * (m + 2)) C = 25 ∧ len C ≤ D ∧ wC C ≤ W ∧
      gok (AccG M) C ∧ ∀ (x : Nat → Bool) (b : Nat), b < 4 →
        upG (strip C) (fun j => bI (dr x j)) (5 * 0 + b) = bI (Nat.beq b (cnt4 x (m + 2))) :=
  match lit_comp M hM m D W hC (fun _ => Ec) with
  | ⟨C, h1, h2, h3, h4, h5, h6⟩ => ⟨C, h1, h2, h3, h4, h5, fun x b hb => by
      have hb5 : b < 5 := Nat.lt_succ_of_lt hb
      rw [h6 x 0 b (by decide) hb5,
        lit_rch (fun _ => Ec) x (xP (cstL (fun _ => Ec)) (cvL (fun _ => Ec)) (ixL (fun _ => Ec)) (dr x))
          (fun l a b ha hb => lit_ok (fun _ => Ec) x l a b ha hb) (m + 2) 0 b hb5,
        cnt_w5 x _ (fun i a b ha hb => lit_ok (fun _ => Ec) x i a b ha hb) (m + 2) b hb5]⟩

/-- the inner-product graph: even layers Ex, odd layers Ey; the variable read at layer l is il x y l. -/
def Eip (l : Nat) : Bool → Nat → Nat → Bool := cond (Nat.beq (md 2 l) 0) Ex Ey

def il (x y : Nat → Bool) (l : Nat) : Bool := cond (Nat.beq (md 2 l) 0) (x (dv 2 l)) (y (dv 2 l))

theorem ip_edges (x y : Nat → Bool) (X : Nat → Bool) (hX : ∀ l a b, a < 5 → b < 5 → ed X l a b = Eip l (il x y l) a b) :
    (∀ i a b, a < 5 → b < 5 → ed X (2 * i) a b = Ex (x i) a b) ∧
    (∀ i a b, a < 5 → b < 5 → ed X (2 * i + 1) a b = Ey (y i) a b) := by
  refine ⟨fun i a b ha hb => ?_, fun i a b ha hb => ?_⟩
  · have h2 : md 2 (2 * i) = 0 ∧ dv 2 (2 * i) = i := md_unique (Nat.zero_lt_succ 1) rfl
    rw [hX (2 * i) a b ha hb]
    unfold Eip il
    rw [h2.1, h2.2]
    rfl
  · have h2 : md 2 (2 * i + 1) = 1 ∧ dv 2 (2 * i + 1) = i := md_unique (Nat.lt_succ_self 1) rfl
    rw [hX (2 * i + 1) a b ha hb]
    unfold Eip il
    rw [h2.1, h2.2]
    rfl

/-- **ip_comp**: inner product mod 2 of m + 1 pairs inherits every CompG (AccG M) circuit of W5-STCONN on
    2 (m + 1) layers (the 4 (m + 1) dual-rail inputs of the interleaved vector il x y; output gate 5 * 0 + 1). -/
theorem ip_comp (M : Nat) (hM : 0 < M) (m D W : Nat) (hC : CompG (AccG M) (2 * m + 2) D W) :
    ∃ C : List (Lay × Nat), okC (2 * (2 * m + 2)) C ∧ lastK (2 * (2 * m + 2)) C = 25 ∧ len C ≤ D ∧ wC C ≤ W ∧
      gok (AccG M) C ∧ ∀ x y : Nat → Bool,
        upG (strip C) (fun j => bI (dr (il x y) j)) (5 * 0 + 1) = bI (ipb x y (m + 1)) :=
  match lit_comp M hM (2 * m) D W hC Eip with
  | ⟨C, h1, h2, h3, h4, h5, h6⟩ => ⟨C, h1, h2, h3, h4, h5, fun x y => by
      have hE := ip_edges x y (xP (cstL Eip) (cvL Eip) (ixL Eip) (dr (il x y)))
        (fun l a b ha hb => lit_ok Eip (il x y) l a b ha hb)
      rw [h6 (il x y) 0 1 (by decide) (by decide)]
      show bI (rch (xP (cstL Eip) (cvL Eip) (ixL Eip) (dr (il x y))) (2 * (m + 1)) 0 1) = bI (ipb x y (m + 1))
      rw [w5_ip x y _ hE.1 hE.2 (m + 1) 1 (by decide)]
      cases ipb x y (m + 1) <;> rfl⟩

end LibAccW5Lit

#print axioms LibAccW5Lit.dr_cond
#print axioms LibAccW5Lit.lit_ok
#print axioms LibAccW5Lit.dv25_lt
#print axioms LibAccW5Lit.ixL_lt
#print axioms LibAccW5Lit.lit_comp
#print axioms LibAccW5Lit.lit_rch
#print axioms LibAccW5Lit.cnt_lt
#print axioms LibAccW5Lit.cnt_step
#print axioms LibAccW5Lit.cnt_w5
#print axioms LibAccW5Lit.cnt_comp
#print axioms LibAccW5Lit.ip_edges
#print axioms LibAccW5Lit.ip_comp

/-
  lib/LocalTern.lean — T46 shared library (G2132, for agent2 G289f-4h-8): local insolubility certificates for the
  4-coverings e·W² = h(s, r) (h a binary quadratic form) and any ternary form A s² + B s r + C r² + D W².
  A finite table over residues mod m (checked by decide/rfl, core Nat.% so the kernel uses GMP) gives
      A x² + B x y + C y² + D z² ≡ 0 (mod m)  ⇒  q ∣ x ∧ q ∣ y            (q ∣ m, e.g. q = m = p, or m = 8, q = 2)
  and lifts it to integers without axioms.
    int_rem       0 < m ⇒ z = m·k + ρ with ρ < m (any z : Int)
    cg_add, cg_mul congruence mod m of sums and products (Cg m X Y := m ∣ X − Y)
    tern_red      the integer form is ≡ the residue form
    tabT, rowT    the Boolean table
    local_obs     tabT m q A B C D = true, A' ≡ A, …, m ∣ A'S² + B'SR + C'R² + D'W²  ⇒  q ∣ S ∧ q ∣ R
    prim_contra   2 ≤ q, uS + vR = 1, q ∣ S, q ∣ R ⇒ False
    no_point      the two together: no point with (S, R) primitive
  Lean 4 core only (Nat.% bridged by LibNatMod.mod_eq_md), proofs by hand, no axioms.
-/
import lib.NormPiA
import lib.NatModBridge
import lib.DivRem

namespace LibLocalTern
open LibGcd LibMod LibNatMod LibNormPiA

/-- X ≡ Y (mod m) -/
def Cg (m : Nat) (X Y : Int) : Prop := IDv (m : Int) (X - Y)

theorem cg_refl (m : Nat) (X : Int) : Cg m X X := ⟨0, by lib_int⟩

theorem cg_add {m : Nat} {X Y X' Y' : Int} (h1 : Cg m X X') (h2 : Cg m Y Y') : Cg m (X + Y) (X' + Y') := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by
    have e : X + Y - (X' + Y') = (X - X') + (Y - Y') := by lib_int
    rw [e, ha, hb]; lib_int⟩

theorem cg_mul {m : Nat} {X Y X' Y' : Int} (h1 : Cg m X X') (h2 : Cg m Y Y') : Cg m (X * Y) (X' * Y') := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a * Y + X' * b, by
    have e : X * Y - X' * Y' = (X - X') * Y + X' * (Y - Y') := by lib_int
    rw [e, ha, hb]; lib_int⟩

theorem lt_add_pos (t r : Nat) : t < r + 1 + t := by
  induction t with
  | zero => exact Nat.succ_pos r
  | succ t ih => exact Nat.succ_lt_succ (by rw [show r + 1 + t = r + 1 + t from rfl] at ih; exact ih)

theorem add_lt_of {r p : Nat} (h : r + 1 < p) : ∃ t, p = r + 1 + t ∧ 0 < t := by
  obtain ⟨t, ht⟩ := le_dest h
  exact ⟨t + 1, by rw [ht]; lib_nat, Nat.succ_pos t⟩

/-- every integer is m·k + ρ with 0 ≤ ρ < m -/
theorem int_rem {m : Nat} (hm : 0 < m) : ∀ z : Int, ∃ k : Int, ∃ ρ : Nat, ρ < m ∧ z = (m : Int) * k + (ρ : Int)
  | Int.ofNat n => by
    obtain ⟨a, r, hn, hr⟩ := LibDivRem.rem_exists hm n
    refine ⟨(a : Int), r, hr, ?_⟩
    have e : Int.ofNat n = Int.ofNat a * Int.ofNat m + Int.ofNat r := by rw [hn]; rfl
    rw [e]; show Int.ofNat a * Int.ofNat m + Int.ofNat r = Int.ofNat m * Int.ofNat a + Int.ofNat r; lib_int
  | Int.negSucc n => by
    obtain ⟨a, r, hn, hr⟩ := LibDivRem.rem_exists hm (n + 1)
    have e0 : ((n : Int) + 1) = (a : Int) * (m : Int) + (r : Int) := by
      have : Int.ofNat (n + 1) = Int.ofNat (a * m + r) := congrArg Int.ofNat hn
      exact this
    rw [← LibIntBox.negSucc_eq, e0]
    cases r with
    | zero => exact ⟨-(a : Int), 0, hm, by
        show -((a : Int) * (m : Int) + 0) = (m : Int) * -(a : Int) + 0; lib_int⟩
    | succ r =>
      obtain ⟨t, ht, _⟩ := add_lt_of hr
      refine ⟨-(a : Int) - 1, t, ?_, ?_⟩
      · rw [ht]
        have := lt_add_pos t r
        exact this
      · have e1 : (m : Int) = ((r : Nat) : Int) + 1 + (t : Int) := by
          rw [ht]; rfl
        rw [e1]
        show -((a : Int) * ((r : Int) + 1 + (t : Int)) + ((r : Int) + 1)) = ((r : Int) + 1 + (t : Int)) * (-(a : Int) - 1) + (t : Int)
        lib_int

/-- the residue table: A x² + B x y + C y² + D z² ≡ 0 (mod m) ⇒ q ∣ x ∧ q ∣ y -/
def rowT (m q A B C D x y z : Nat) : Bool :=
  !(Nat.beq ((A * (x * x) + B * (x * y) + C * (y * y) + D * (z * z)) % m) 0) || (Nat.beq (x % q) 0 && Nat.beq (y % q) 0)

def allT (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allT f n

theorem allT_spec (f : Nat → Bool) : ∀ n, allT f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    unfold allT at h
    cases hf : f n with
    | false => rw [hf] at h; exact Bool.noConfusion h
    | true =>
      rw [hf] at h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl hl => exact allT_spec f n h i hl
      | inr he => rw [he]; exact hf

def tabT (m q A B C D : Nat) : Bool :=
  allT (fun x => allT (fun y => allT (fun z => rowT m q A B C D x y z) m) m) m

theorem tabT_row {m q A B C D : Nat} (h : tabT m q A B C D = true) {x y z : Nat} (hx : x < m) (hy : y < m) (hz : z < m) :
    rowT m q A B C D x y z = true :=
  allT_spec _ m (allT_spec _ m (allT_spec _ m h x hx) y hy) z hz

theorem beq_of_eq {a b : Nat} (h : a = b) : Nat.beq a b = true := by rw [h]; exact beq_self b

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => rfl

theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact h

/-- m ∣ N (as Int) ⇒ N % m = 0 -/
theorem mod_zero {m N : Nat} (hm : 0 < m) (h : IDv (m : Int) (N : Int)) : N % m = 0 := by
  rw [mod_eq_md hm]; exact md_zero_of_dvd hm (idv_nat h)

/-- x % q = 0 ⇒ q ∣ x (as Int) -/
theorem idv_of_mod {q x : Nat} (hq : 0 < q) (h : x % q = 0) : IDv (q : Int) (x : Int) := by
  rw [mod_eq_md hq] at h
  obtain ⟨c, hc⟩ := dvd_of_md_zero h
  exact ⟨(c : Int), by rw [hc]; rfl⟩

/-- the integer form is congruent to the residue form -/
theorem tern_red {m A B C D : Nat} {A' B' C' D' S R W : Int} {x y z : Nat}
    (hA : Cg m A' A) (hB : Cg m B' B) (hC : Cg m C' C) (hD : Cg m D' D)
    (hS : Cg m S x) (hR : Cg m R y) (hW : Cg m W z) :
    Cg m (A' * (S * S) + B' * (S * R) + C' * (R * R) + D' * (W * W))
      (((A * (x * x) + B * (x * y) + C * (y * y) + D * (z * z) : Nat) : Int)) := by
  show Cg m _ ((A : Int) * ((x : Int) * (x : Int)) + (B : Int) * ((x : Int) * (y : Int))
    + (C : Int) * ((y : Int) * (y : Int)) + (D : Int) * ((z : Int) * (z : Int)))
  exact cg_add (cg_add (cg_add (cg_mul hA (cg_mul hS hS)) (cg_mul hB (cg_mul hS hR))) (cg_mul hC (cg_mul hR hR)))
    (cg_mul hD (cg_mul hW hW))

theorem cg_of_rem {m : Nat} {Z k : Int} {ρ : Nat} (h : Z = (m : Int) * k + (ρ : Int)) : Cg m Z ρ :=
  ⟨k, by rw [h]; lib_int⟩

theorem idv_trans_cg {m q : Nat} {Z : Int} {ρ : Nat} (hqm : IDv (q : Int) (m : Int)) (hZ : Cg m Z ρ)
    (hρ : IDv (q : Int) (ρ : Int)) : IDv (q : Int) Z := by
  obtain ⟨t, ht⟩ := hqm; obtain ⟨k, hk⟩ := hZ; obtain ⟨c, hc⟩ := hρ
  exact ⟨t * k + c, by
    have e : Z = (Z - (ρ : Int)) + (ρ : Int) := by lib_int
    rw [e, hk, hc, ht]; lib_int⟩

/-- **Local obstruction from a residue table.** -/
theorem local_obs {m q A B C D : Nat} (hm : 0 < m) (hq : 0 < q) (hqm : IDv (q : Int) (m : Int))
    (ht : tabT m q A B C D = true) {A' B' C' D' S R W : Int}
    (hA : Cg m A' A) (hB : Cg m B' B) (hC : Cg m C' C) (hD : Cg m D' D)
    (e : IDv (m : Int) (A' * (S * S) + B' * (S * R) + C' * (R * R) + D' * (W * W))) :
    IDv (q : Int) S ∧ IDv (q : Int) R := by
  obtain ⟨kS, x, hx, eS⟩ := int_rem hm S
  obtain ⟨kR, y, hy, eR⟩ := int_rem hm R
  obtain ⟨kW, z, hz, eW⟩ := int_rem hm W
  have hS := cg_of_rem eS
  have hR := cg_of_rem eR
  have hW := cg_of_rem eW
  obtain ⟨c1, hc1⟩ := tern_red hA hB hC hD hS hR hW
  obtain ⟨c0, hc0⟩ := e
  have hN : IDv (m : Int) (((A * (x * x) + B * (x * y) + C * (y * y) + D * (z * z) : Nat) : Int)) := by
    refine ⟨c0 - c1, ?_⟩
    generalize (((A * (x * x) + B * (x * y) + C * (y * y) + D * (z * z) : Nat) : Int)) = N at hc1
    generalize A' * (S * S) + B' * (S * R) + C' * (R * R) + D' * (W * W) = F at hc0 hc1
    have e2 : N = F - (F - N) := by lib_int
    rw [e2, hc1, hc0]; lib_int
  have h0 := beq_of_eq (mod_zero hm hN)
  have hrow := tabT_row ht hx hy hz
  unfold rowT at hrow
  rw [h0] at hrow
  have hb : (Nat.beq (x % q) 0 && Nat.beq (y % q) 0) = true := hrow
  exact ⟨idv_trans_cg hqm hS (idv_of_mod hq (LibMod.beq_true (and_l hb))),
    idv_trans_cg hqm hR (idv_of_mod hq (LibMod.beq_true (and_r hb)))⟩

/-- a common divisor q ≥ 2 of a primitive pair is impossible -/
theorem prim_contra {q : Nat} (hq : 2 ≤ q) {S R u v : Int} (huv : u * S + v * R = 1)
    (hS : IDv (q : Int) S) (hR : IDv (q : Int) R) : False := by
  obtain ⟨a, ha⟩ := hS; obtain ⟨b, hb⟩ := hR
  have e : (1 : Int) = (q : Int) * (u * a + v * b) := by rw [← huv, ha, hb]; lib_int
  have e2 : q ∣ 1 := by
    have := congrArg Int.natAbs e
    rw [natAbs_mul] at this
    exact ⟨_, this⟩
  have := dvd_one' e2
  rw [this] at hq
  exact absurd hq (by decide)

/-- **No point with primitive (S, R).** -/
theorem no_point {m q A B C D : Nat} (hm : 0 < m) (hq : 2 ≤ q) (hqm : IDv (q : Int) (m : Int))
    (ht : tabT m q A B C D = true) {A' B' C' D' S R W u v : Int}
    (hA : Cg m A' A) (hB : Cg m B' B) (hC : Cg m C' C) (hD : Cg m D' D) (huv : u * S + v * R = 1)
    (e : A' * (S * S) + B' * (S * R) + C' * (R * R) + D' * (W * W) = 0) : False := by
  have hq0 : 0 < q := Nat.lt_of_lt_of_le (by decide) hq
  have e' : IDv (m : Int) (A' * (S * S) + B' * (S * R) + C' * (R * R) + D' * (W * W)) := ⟨0, by rw [e]; lib_int⟩
  obtain ⟨h1, h2⟩ := local_obs hm hq0 hqm ht hA hB hC hD e'
  exact prim_contra hq huv h1 h2

/-- example: 3W² = s² + r² has no point with gcd(s, r) = 1 (table mod 3: −s² − r² + 3W² ≡ 2s² + 2r²) -/
theorem ex3 : tabT 3 3 2 0 2 0 = true := by decide

theorem ex3_no (S R W u v : Int) (huv : u * S + v * R = 1) (e : 3 * (W * W) = S * S + R * R) : False :=
  no_point (m := 3) (q := 3) (A := 2) (B := 0) (C := 2) (D := 0) (by decide) (by decide) ⟨1, rfl⟩ ex3
    (A' := -1) (B' := 0) (C' := -1) (D' := 3) ⟨-1, rfl⟩ (cg_refl 3 0) ⟨-1, rfl⟩ ⟨1, rfl⟩ huv
    (by rw [show -1 * (S * S) + 0 * (S * R) + -1 * (R * R) + 3 * (W * W) = 3 * (W * W) - (S * S + R * R) by lib_int, e]; lib_int)

end LibLocalTern

#print axioms LibLocalTern.cg_add
#print axioms LibLocalTern.cg_mul
#print axioms LibLocalTern.int_rem
#print axioms LibLocalTern.allT_spec
#print axioms LibLocalTern.tabT_row
#print axioms LibLocalTern.mod_zero
#print axioms LibLocalTern.idv_of_mod
#print axioms LibLocalTern.tern_red
#print axioms LibLocalTern.local_obs
#print axioms LibLocalTern.prim_contra
#print axioms LibLocalTern.no_point
#print axioms LibLocalTern.ex3
#print axioms LibLocalTern.ex3_no

#print axioms LibLocalTern.cg_refl
#print axioms LibLocalTern.lt_add_pos
#print axioms LibLocalTern.add_lt_of
#print axioms LibLocalTern.beq_of_eq
#print axioms LibLocalTern.and_l
#print axioms LibLocalTern.and_r
#print axioms LibLocalTern.cg_of_rem
#print axioms LibLocalTern.idv_trans_cg

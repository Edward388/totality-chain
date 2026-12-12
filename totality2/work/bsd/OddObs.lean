/-
  bsd/OddObs.lean — T39 (goal G289f-4h-4, tool): local obstructions at an odd prime p for the 2-descent classes (1, d)
  of E_n : y² = x(x − n)(x + n), with n and d symbolic. For integers U, V, W, Z with
      e1 : U² − n·Z² = d·V²,        e2 : d·(U² + n·Z²) = W²,
  each lemma concludes p ∣ U and p ∣ Z (against gcd(X, T) = 1 downstream, X = U², T = Z). The residue conditions
  are finite tables checked by rfl at each instance (sizes p and p²).
    tabQ, tab1        a·u² + b·v² ≡ 0 ⇒ u ≡ v ≡ 0 (mod p);   a·u² ≡ 0 ⇒ u ≡ 0 (mod p)
    pdiv_of           r ≡ 0 (mod p) ⇒ p ∣ p·q + r
    aniso, zero1      the two tables applied to integers
    ofNat_ne, idv_sub, idv_add', idv_of_eq   bookkeeping
    case_a            p ∣ n = p·n₁, p ∤ n₁, d not a square mod p
    case_c            p ∤ n, d = p·d₁, p ∤ 2·d₁ and p ∤ 2·d₁·n (always, for p odd prime)
    case_b1           n = p·n₁, d = p·d₁, n₁·z² + d₁·v² anisotropic mod p
    case_b2           n = p·n₁, d = p·d₁, d₁n₁·z² − w² anisotropic mod p
  Lean 4 core plus bsd/Adic2 (sq_res, mod_zero_of), bsd/CopReduce (int_cancel).
-/
import bsd.Adic2
import bsd.CopReduce

namespace OddObs
open LibGcd LibInt SqRes Res97b Adic2

def rowQ (p a b u v : Nat) : Bool :=
  imp (Nat.beq ((a * (u * u) + b * (v * v)) % p) 0) (Nat.beq (u % p) 0 && Nat.beq (v % p) 0)

def tabQ (p a b : Nat) : Bool := allBelow (fun u => allBelow (fun v => rowQ p a b u v) p) p

def row1 (p a u : Nat) : Bool := imp (Nat.beq ((a * (u * u)) % p) 0) (Nat.beq (u % p) 0)

def tab1 (p a : Nat) : Bool := allBelow (fun u => row1 p a u) p

theorem tabQ_row {p a b : Nat} (ht : tabQ p a b = true) {u v : Nat} (hu : u < p) (hv : v < p) :
    rowQ p a b u v = true :=
  all_below _ p v (all_below _ p u ht hu) hv

theorem tab1_row {p a : Nat} (ht : tab1 p a = true) {u : Nat} (hu : u < p) : row1 p a u = true :=
  all_below _ p u ht hu

theorem pdiv_of (p : Nat) (hp : 0 < p) (q : Int) (r : Nat) (hr : Nat.beq (r % p) 0 = true) :
    IDv (Int.ofNat p) (Int.ofNat p * q + Int.ofNat r) := by
  obtain ⟨c, hc⟩ := mod_rel p hp r
  rw [LibMod.beq_true hr] at hc
  refine ⟨q + c, ?_⟩
  have e : Int.ofNat r = Int.ofNat p * c := by rw [← hc]; lib_int
  rw [e]; lib_int

theorem ofNat_ne (p : Nat) (hp : 0 < p) : Int.ofNat p ≠ 0 := by
  intro h
  cases p with
  | zero => exact Nat.lt_irrefl 0 hp
  | succ k => exact Nat.noConfusion (Int.ofNat.inj h)

theorem idv_of_eq {p A B : Int} (e : A = p * B) : IDv p A := ⟨B, e⟩

theorem idv_add' {p A B : Int} (h1 : IDv p A) (h2 : IDv p B) : IDv p (A + B) := by
  obtain ⟨a, ea⟩ := h1; obtain ⟨b, eb⟩ := h2
  exact ⟨a + b, by rw [ea, eb]; lib_int⟩

theorem idv_sub {p A B : Int} (h1 : IDv p A) (h2 : IDv p B) : IDv p (A - B) := by
  obtain ⟨a, ea⟩ := h1; obtain ⟨b, eb⟩ := h2
  exact ⟨a - b, by rw [ea, eb]; lib_int⟩

/-- an anisotropic binary form modulo p, applied to integers -/
theorem aniso (p a b : Nat) (hp : 0 < p) (ht : tabQ p a b = true) (A B U V : Int)
    (ha : IDv (Int.ofNat p) (Int.ofNat a - A)) (hb : IDv (Int.ofNat p) (Int.ofNat b - B))
    (e : IDv (Int.ofNat p) (A * (U * U) + B * (V * V))) : IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) V := by
  obtain ⟨qu, ru, hru, hU⟩ := IntDivMod.int_divmod p hp U
  obtain ⟨qv, rv, hrv, hV⟩ := IntDivMod.int_divmod p hp V
  have sU := sq_res p qu ru
  have sV := sq_res p qv rv
  rw [← hU] at sU
  rw [← hV] at sV
  have m : IDv (Int.ofNat p) (Int.ofNat (a * (ru * ru) + b * (rv * rv))) := by
    obtain ⟨a1, ea1⟩ := sU
    obtain ⟨a2, ea2⟩ := sV
    obtain ⟨b1, eb1⟩ := ha
    obtain ⟨b2, eb2⟩ := hb
    obtain ⟨c0, ec0⟩ := e
    refine ⟨-a1 * Int.ofNat a - a2 * Int.ofNat b + b1 * (U * U) + b2 * (V * V) + c0, ?_⟩
    have e' : Int.ofNat (a * (ru * ru) + b * (rv * rv))
        = -(U * U - Int.ofNat (ru * ru)) * Int.ofNat a - (V * V - Int.ofNat (rv * rv)) * Int.ofNat b
          + (Int.ofNat a - A) * (U * U) + (Int.ofNat b - B) * (V * V) + (A * (U * U) + B * (V * V)) := by lib_int
    rw [e', ea1, ea2, eb1, eb2, ec0]; lib_int
  have hrow := tabQ_row ht hru hrv
  have hpar := imp_mp hrow (mod_zero_of hp m)
  exact ⟨by rw [hU]; exact pdiv_of p hp qu ru (and_left hpar), by rw [hV]; exact pdiv_of p hp qv rv (and_right hpar)⟩

/-- a·z² ≡ 0 ⇒ z ≡ 0 modulo p, applied to integers -/
theorem zero1 (p a : Nat) (hp : 0 < p) (ht : tab1 p a = true) (A Z : Int)
    (ha : IDv (Int.ofNat p) (Int.ofNat a - A)) (e : IDv (Int.ofNat p) (A * (Z * Z))) : IDv (Int.ofNat p) Z := by
  obtain ⟨qz, rz, hrz, hZ⟩ := IntDivMod.int_divmod p hp Z
  have sZ := sq_res p qz rz
  rw [← hZ] at sZ
  have m : IDv (Int.ofNat p) (Int.ofNat (a * (rz * rz))) := by
    obtain ⟨a1, ea1⟩ := sZ
    obtain ⟨b1, eb1⟩ := ha
    obtain ⟨c0, ec0⟩ := e
    refine ⟨-a1 * Int.ofNat a + b1 * (Z * Z) + c0, ?_⟩
    have e' : Int.ofNat (a * (rz * rz))
        = -(Z * Z - Int.ofNat (rz * rz)) * Int.ofNat a + (Int.ofNat a - A) * (Z * Z) + A * (Z * Z) := by lib_int
    rw [e', ea1, eb1, ec0]; lib_int
  have hrow := tab1_row ht hrz
  have hz := imp_mp hrow (mod_zero_of hp m)
  rw [hZ]; exact pdiv_of p hp qz rz hz

/-- p ∣ n = p·n₁ with p ∤ n₁, and d not a square modulo p (table: u² + c·v², c ≡ −d) -/
theorem case_a (p n1c dc : Nat) (hp : 0 < p) (ht1 : tabQ p 1 dc = true) (ht2 : tab1 p n1c = true)
    (n1 d : Int) (hn1 : IDv (Int.ofNat p) (Int.ofNat n1c - n1)) (hd : IDv (Int.ofNat p) (Int.ofNat dc + d))
    (U V Z : Int) (e1 : U * U - (Int.ofNat p * n1) * (Z * Z) = d * (V * V)) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) Z := by
  have e0 : U * U - (Int.ofNat p * n1) * (Z * Z) - d * (V * V) = 0 := by rw [e1]; lib_int
  have s1 : IDv (Int.ofNat p) (1 * (U * U) + (-d) * (V * V)) := by
    refine ⟨n1 * (Z * Z), ?_⟩
    have e : 1 * (U * U) + (-d) * (V * V)
        = (U * U - (Int.ofNat p * n1) * (Z * Z) - d * (V * V)) + Int.ofNat p * (n1 * (Z * Z)) := by lib_int
    rw [e, e0]; lib_int
  have ha : IDv (Int.ofNat p) (Int.ofNat 1 - 1) := ⟨0, by lib_int⟩
  have hb : IDv (Int.ofNat p) (Int.ofNat dc - -d) := by
    obtain ⟨c, hc⟩ := hd
    exact ⟨c, by rw [← hc]; lib_int⟩
  have ⟨hU, hV⟩ := aniso p 1 dc hp ht1 1 (-d) U V ha hb s1
  refine ⟨hU, ?_⟩
  obtain ⟨U1, eU⟩ := hU
  obtain ⟨V1, eV⟩ := hV
  have e2 : Int.ofNat p * (n1 * (Z * Z)) = Int.ofNat p * (Int.ofNat p * (U1 * U1) - Int.ofNat p * (d * (V1 * V1))) := by
    have e : Int.ofNat p * (n1 * (Z * Z))
        = Int.ofNat p * (Int.ofNat p * (U1 * U1) - Int.ofNat p * (d * (V1 * V1)))
          - (U * U - (Int.ofNat p * n1) * (Z * Z) - d * (V * V)) := by rw [eU, eV]; lib_int
    rw [e, e0]; lib_int
  have e3 := CopReduce.int_cancel (ofNat_ne p hp) e2
  exact zero1 p n1c hp ht2 n1 Z hn1 ⟨U1 * U1 - d * (V1 * V1), by rw [e3]; lib_int⟩

/-- p ∤ n, d = p·d₁ (tables: 2d₁·u² and 2d₁n·z² vanish only at 0, and 1·w²) -/
theorem case_c (p c2 c3 : Nat) (hp : 0 < p) (t1 : tab1 p 1 = true) (t2 : tab1 p c2 = true) (t3 : tab1 p c3 = true)
    (n d1 : Int) (h2 : IDv (Int.ofNat p) (Int.ofNat c2 - 2 * d1)) (h3 : IDv (Int.ofNat p) (Int.ofNat c3 - 2 * d1 * n))
    (U V W Z : Int) (e1 : U * U - n * (Z * Z) = (Int.ofNat p * d1) * (V * V))
    (e2 : (Int.ofNat p * d1) * (U * U + n * (Z * Z)) = W * W) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) Z := by
  have h1 : IDv (Int.ofNat p) (Int.ofNat 1 - 1) := ⟨0, by lib_int⟩
  have hW : IDv (Int.ofNat p) W :=
    zero1 p 1 hp t1 1 W h1 ⟨d1 * (U * U + n * (Z * Z)), by rw [← e2]; lib_int⟩
  obtain ⟨W1, eW⟩ := hW
  have e3 : Int.ofNat p * (d1 * (U * U + n * (Z * Z))) = Int.ofNat p * (Int.ofNat p * (W1 * W1)) := by
    have e : Int.ofNat p * (d1 * (U * U + n * (Z * Z))) = (Int.ofNat p * d1) * (U * U + n * (Z * Z)) := by lib_int
    rw [e, e2, eW]; lib_int
  have e4 := CopReduce.int_cancel (ofNat_ne p hp) e3
  have sA : IDv (Int.ofNat p) (d1 * (U * U + n * (Z * Z))) := ⟨W1 * W1, e4⟩
  have sB : IDv (Int.ofNat p) (d1 * (U * U - n * (Z * Z))) := ⟨d1 * d1 * (V * V), by rw [e1]; lib_int⟩
  have sU : IDv (Int.ofNat p) ((2 * d1) * (U * U)) := by
    have e : (2 * d1) * (U * U) = d1 * (U * U + n * (Z * Z)) + d1 * (U * U - n * (Z * Z)) := by lib_int
    rw [e]; exact idv_add' sA sB
  have sZ : IDv (Int.ofNat p) ((2 * d1 * n) * (Z * Z)) := by
    have e : (2 * d1 * n) * (Z * Z) = d1 * (U * U + n * (Z * Z)) - d1 * (U * U - n * (Z * Z)) := by lib_int
    rw [e]; exact idv_sub sA sB
  exact ⟨zero1 p c2 hp t2 (2 * d1) U h2 sU, zero1 p c3 hp t3 (2 * d1 * n) Z h3 sZ⟩

/-- the first step of case b: p ∣ U, and the reduced equation p·U₁² − n₁Z² = d₁V² -/
theorem case_b0 (p : Nat) (hp : 0 < p) (t1 : tab1 p 1 = true) (n1 d1 U V Z : Int)
    (e1 : U * U - (Int.ofNat p * n1) * (Z * Z) = (Int.ofNat p * d1) * (V * V)) :
    ∃ U1, U = Int.ofNat p * U1 ∧ Int.ofNat p * (U1 * U1) - n1 * (Z * Z) = d1 * (V * V) := by
  have h1 : IDv (Int.ofNat p) (Int.ofNat 1 - 1) := ⟨0, by lib_int⟩
  have hU : IDv (Int.ofNat p) U :=
    zero1 p 1 hp t1 1 U h1 ⟨n1 * (Z * Z) + d1 * (V * V), by
      have e : 1 * (U * U) = (U * U - (Int.ofNat p * n1) * (Z * Z)) + (Int.ofNat p * n1) * (Z * Z) := by lib_int
      rw [e, e1]; lib_int⟩
  obtain ⟨U1, eU⟩ := hU
  refine ⟨U1, eU, CopReduce.int_cancel (ofNat_ne p hp) ?_⟩
  have e : Int.ofNat p * (Int.ofNat p * (U1 * U1) - n1 * (Z * Z))
      = U * U - (Int.ofNat p * n1) * (Z * Z) := by rw [eU]; lib_int
  rw [e, e1]; lib_int

/-- n = p·n₁, d = p·d₁ and n₁·z² + d₁·v² anisotropic modulo p -/
theorem case_b1 (p a b : Nat) (hp : 0 < p) (t1 : tab1 p 1 = true) (ht : tabQ p a b = true)
    (n1 d1 : Int) (ha : IDv (Int.ofNat p) (Int.ofNat a - n1)) (hb : IDv (Int.ofNat p) (Int.ofNat b - d1))
    (U V Z : Int) (e1 : U * U - (Int.ofNat p * n1) * (Z * Z) = (Int.ofNat p * d1) * (V * V)) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) Z := by
  obtain ⟨U1, eU, e⟩ := case_b0 p hp t1 n1 d1 U V Z e1
  refine ⟨⟨U1, eU⟩, (aniso p a b hp ht n1 d1 Z V ha hb ⟨U1 * U1, ?_⟩).1⟩
  have e' : n1 * (Z * Z) + d1 * (V * V) = Int.ofNat p * (U1 * U1) - (Int.ofNat p * (U1 * U1) - n1 * (Z * Z) - d1 * (V * V)) := by
    lib_int
  have e0 : Int.ofNat p * (U1 * U1) - n1 * (Z * Z) - d1 * (V * V) = 0 := by rw [e]; lib_int
  rw [e', e0]; lib_int

/-- n = p·n₁, d = p·d₁ and d₁n₁·z² − w² anisotropic modulo p (table a ≡ d₁n₁, b ≡ −1) -/
theorem case_b2 (p a b : Nat) (hp : 0 < p) (t1 : tab1 p 1 = true) (ht : tabQ p a b = true)
    (n1 d1 : Int) (ha : IDv (Int.ofNat p) (Int.ofNat a - d1 * n1)) (hb : IDv (Int.ofNat p) (Int.ofNat b + 1))
    (U V W Z : Int) (e1 : U * U - (Int.ofNat p * n1) * (Z * Z) = (Int.ofNat p * d1) * (V * V))
    (e2 : (Int.ofNat p * d1) * (U * U + (Int.ofNat p * n1) * (Z * Z)) = W * W) :
    IDv (Int.ofNat p) U ∧ IDv (Int.ofNat p) Z := by
  obtain ⟨U1, eU, _⟩ := case_b0 p hp t1 n1 d1 U V Z e1
  have h1 : IDv (Int.ofNat p) (Int.ofNat 1 - 1) := ⟨0, by lib_int⟩
  have eW2 : W * W = Int.ofNat p * (Int.ofNat p * (d1 * (Int.ofNat p * (U1 * U1) + n1 * (Z * Z)))) := by
    rw [← e2, eU]; lib_int
  have hW : IDv (Int.ofNat p) W :=
    zero1 p 1 hp t1 1 W h1 ⟨Int.ofNat p * (d1 * (Int.ofNat p * (U1 * U1) + n1 * (Z * Z))), by rw [eW2]; lib_int⟩
  obtain ⟨W1, eW⟩ := hW
  have c1 : Int.ofNat p * (Int.ofNat p * (W1 * W1))
      = Int.ofNat p * (Int.ofNat p * (d1 * (Int.ofNat p * (U1 * U1) + n1 * (Z * Z)))) := by
    have e : Int.ofNat p * (Int.ofNat p * (W1 * W1)) = W * W := by rw [eW]; lib_int
    rw [e, eW2]
  have c2 := CopReduce.int_cancel (ofNat_ne p hp) (CopReduce.int_cancel (ofNat_ne p hp) c1)
  have hb' : IDv (Int.ofNat p) (Int.ofNat b - -1) := by
    obtain ⟨c, hc⟩ := hb
    exact ⟨c, by rw [← hc]; lib_int⟩
  refine ⟨⟨U1, eU⟩, (aniso p a b hp ht (d1 * n1) (-1) Z W1 ha hb' ⟨-(d1 * (U1 * U1)), ?_⟩).1⟩
  rw [c2]; lib_int

end OddObs

#print axioms OddObs.tabQ_row
#print axioms OddObs.tab1_row
#print axioms OddObs.pdiv_of
#print axioms OddObs.ofNat_ne
#print axioms OddObs.idv_of_eq
#print axioms OddObs.idv_add'
#print axioms OddObs.idv_sub
#print axioms OddObs.aniso
#print axioms OddObs.zero1
#print axioms OddObs.case_a
#print axioms OddObs.case_c
#print axioms OddObs.case_b0
#print axioms OddObs.case_b1
#print axioms OddObs.case_b2

/-
  lib/CRTList.lean — T46 shared library, cycle 303: Chinese remainder theorem (lists).

    cop m n          ∀ d, d ∣ m → d ∣ n → d = 1
    cop_mul          cop m n, cop m n' ⇒ cop m (n n')
    prodM ps         Π moduli
    crt_list         moduli positive and pairwise coprime ⇒ ∃ x, x ≡ a (mod m) for every (m, a)
    dvd_sub_of_md    0 < m, md m x = md m y, y ≤ x ⇒ m ∣ x − y                         (cycle 304)
    prodM_dvd        every m_i ∣ r (pairwise coprime) ⇒ Π m_i ∣ r
    crt_unique       y ≤ x, x ≡ y (mod m_i) for all i ⇒ Π m_i ∣ x − y
  (Induction on LibCRT.crt (two moduli); SqRes24.md_div reduces a remainder mod M to the divisor m.)
  Lean 4 core only, no axioms.
-/
import lib.CRT
import lib.SqRes24
import lib.NatSub

namespace LibCRTList
open LibMod

def cop (m n : Nat) : Prop := ∀ d, d ∣ m → d ∣ n → d = 1

theorem dvd_trans' {a b c : Nat} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨k, hk⟩ := h1; obtain ⟨l, hl⟩ := h2
  exact ⟨k * l, by rw [hl, hk]; lib_nat⟩

theorem cop_mul {m n n' : Nat} (h1 : cop m n) (h2 : cop m n') : cop m (n * n') := by
  intro d hdm hdnn
  have hdn : cop d n := fun e he hen => h1 e (dvd_trans' he hdm) hen
  have : d ∣ n' := LibGcd.gauss hdn (by obtain ⟨k, hk⟩ := hdnn; exact ⟨k, by rw [show n' * n = n * n' by lib_nat, hk]⟩)
  exact h2 d hdm this

theorem cop_one (m : Nat) : cop m 1 := fun d _ h => LibGcd.dvd_one' h

def prodM : List (Nat × Nat) → Nat
  | [] => 1
  | p :: ps => p.1 * prodM ps

theorem dvd_prodM : ∀ (ps : List (Nat × Nat)) (p : Nat × Nat), p ∈ ps → p.1 ∣ prodM ps
  | [], _, h => nomatch h
  | q :: ps, p, h => by
    cases h with
    | head => exact ⟨prodM ps, rfl⟩
    | tail _ h' =>
      obtain ⟨k, hk⟩ := dvd_prodM ps p h'
      exact ⟨q.1 * k, by show q.1 * prodM ps = _; rw [hk]; lib_nat⟩

theorem prodM_pos : ∀ (ps : List (Nat × Nat)), (∀ p, p ∈ ps → 0 < p.1) → 0 < prodM ps
  | [], _ => Nat.zero_lt_one
  | q :: ps, h => Nat.mul_pos (h q (.head _)) (prodM_pos ps (fun p hp => h p (.tail _ hp)))

/-- Pairwise coprime (each element with all later ones). -/
def PCop : List (Nat × Nat) → Prop
  | [] => True
  | p :: ps => (∀ q, q ∈ ps → cop p.1 q.1) ∧ PCop ps

theorem cop_prodM (m : Nat) : ∀ ps : List (Nat × Nat), (∀ q, q ∈ ps → cop m q.1) → cop m (prodM ps)
  | [], _ => cop_one m
  | q :: ps, h => cop_mul (h q (.head _)) (cop_prodM m ps (fun r hr => h r (.tail _ hr)))

/-- **List CRT.** -/
theorem crt_list : ∀ ps : List (Nat × Nat), (∀ p, p ∈ ps → 0 < p.1) → PCop ps →
    ∃ x, ∀ p, p ∈ ps → md p.1 x = md p.1 p.2
  | [], _, _ => ⟨0, fun _ h => nomatch h⟩
  | p :: ps, hpos, ⟨hc, hrest⟩ => by
    obtain ⟨y, hy⟩ := crt_list ps (fun q hq => hpos q (.tail _ hq)) hrest
    have hM := prodM_pos ps (fun q hq => hpos q (.tail _ hq))
    obtain ⟨x, hx1, hx2⟩ := LibCRT.crt (hpos p (.head _)) hM (cop_prodM p.1 ps hc) p.2 y
    refine ⟨x, fun q hq => ?_⟩
    cases hq with
    | head => exact hx1
    | tail _ hq' =>
      have hq0 := hpos q (.tail _ hq')
      have hd := dvd_prodM ps q hq'
      rw [← LibSqRes24.md_div hq0 hd x, hx2, LibSqRes24.md_div hq0 hd y, hy q hq']

theorem dvd_sub_of_md {m x y : Nat} (hm : 0 < m) (h : md m x = md m y) (hyx : y ≤ x) : m ∣ x - y := by
  have ex := spec m x
  have ey := spec m y
  have hq : dv m y ≤ dv m x := by
    cases Nat.lt_or_ge (dv m x) (dv m y) with
    | inr g => exact g
    | inl l =>
      exfalso
      obtain ⟨t, ht⟩ := LibNatSub.le_ex (show dv m x + 1 ≤ dv m y from l)
      obtain ⟨u, hu⟩ := LibNatSub.le_ex hm
      have hxy : x + 1 ≤ y := by
        rw [ex, ey, h, ht, hu]
        rw [show (1 + u) * (dv (1 + u) x + 1 + t) + md (1 + u) y = ((1 + u) * dv (1 + u) x + md (1 + u) y + 1) + (u + (1 + u) * t) by lib_nat]
        exact Nat.le_add_right _ _
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hxy hyx)
  obtain ⟨d, hd⟩ := LibNatSub.le_ex hq
  exact ⟨d, by rw [ex, ey, h, hd, show m * (dv m y + d) + md m y = (m * dv m y + md m y) + m * d by lib_nat, LibNatSub.add_sub_l]⟩

theorem prodM_dvd (r : Nat) : ∀ ps : List (Nat × Nat), PCop ps → (∀ p, p ∈ ps → p.1 ∣ r) → prodM ps ∣ r
  | [], _, _ => ⟨r, by show r = 1 * r; lib_nat⟩
  | p :: ps, ⟨hc, hrest⟩, h =>
    LibGcd.coprime_mul_dvd (cop_prodM p.1 ps hc) (h p (.head _)) (prodM_dvd r ps hrest (fun q hq => h q (.tail _ hq)))

/-- **CRT uniqueness.** -/
theorem crt_unique (ps : List (Nat × Nat)) (hpos : ∀ p, p ∈ ps → 0 < p.1) (hc : PCop ps) (x y : Nat) (hyx : y ≤ x)
    (h : ∀ p, p ∈ ps → md p.1 x = md p.1 y) : prodM ps ∣ x - y :=
  prodM_dvd (x - y) ps hc (fun p hp => dvd_sub_of_md (hpos p hp) (h p hp) hyx)

end LibCRTList

#print axioms LibCRTList.cop_mul
#print axioms LibCRTList.crt_list
#print axioms LibCRTList.dvd_sub_of_md
#print axioms LibCRTList.prodM_dvd
#print axioms LibCRTList.crt_unique

#print axioms LibCRTList.dvd_trans'
#print axioms LibCRTList.cop_one
#print axioms LibCRTList.dvd_prodM
#print axioms LibCRTList.prodM_pos
#print axioms LibCRTList.cop_prodM

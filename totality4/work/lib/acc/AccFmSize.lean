/-
  lib/acc/AccFmSize.lean — T46 shared library, P vs NP cell 5' (round 1528, S5-b step 4). The wire bound of
  comp_of_forms in terms of the formulas themselves, and the modulus condition of InAccD (every modulus at most M) in
  the gate class AccG (M!). cA f counts the constructors of f and of its argument lists (at most the length of its
  code); the table of f adds at most cA f node inputs (tab_size), and m <= M implies m = 0 or m divides fac M (dvd_fac).
    cA, cL, tabW_ext, tab_size, tbF_size     node inputs of the table bounded by the formula counts
    fac, dvd_fac, modP_mono                  moduli at most M are 0 or divisors of M!
    comp_of_formsM                           25 formulas of depth <= dd, moduli <= M computing rch:
                                             CompG (AccG (fac M)) n (dd + 2) ((dd + 1) (2 S) + 25), S = sum of cA (F k)
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.acc.AccFmCirc
namespace LibAccFmSize
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccFmTab (Node Tab ext tbA tbL beq_lt ext_top)
open LibAccFmCirc (tbF T0 tabW nodeW lenL modP modPL comp_of_forms)
open LibAccW5SplitG (CompG AccG w5_monoG)
open LibAccW5Reach (rch)
open Found.Pnp815 (AF AFL evA dpA)

mutual
/-- constructors of a formula and of its argument lists (each costs at least one bit of the code encA). -/
def cA : AF → Nat
  | .var _ => 1
  | .neg f => cA f + 1
  | .andG l => cL l + 1
  | .orG l => cL l + 1
  | .modG _ l => cL l + 1
def cL : AFL → Nat
  | .nil => 1
  | .cons f l => cA f + cL l + 1
end

theorem tabW_ext (T : Tab) (n : Node) : tabW (ext T n) = tabW T + nodeW n := by
  show gsum (fun j => nodeW ((ext T n).2 j)) T.1 + nodeW ((ext T n).2 T.1) = gsum (fun j => nodeW (T.2 j)) T.1 + nodeW n
  rw [ext_top, gsum_congr (fun j => nodeW ((ext T n).2 j)) (fun j => nodeW (T.2 j)) T.1 (fun j hj => by
    show nodeW (cond (Nat.beq j T.1) n (T.2 j)) = nodeW (T.2 j)
    rw [beq_lt hj]; rfl)]

mutual
/-- **tab_size.** The table of f adds at most cA f node inputs. -/
theorem tab_size : ∀ (f : AF) (T : Tab), tabW (tbA f T).1 ≤ tabW T + cA f
  | .var i, T => Nat.le_of_eq (tabW_ext T (0, i, []))
  | .neg f, T => Nat.le_trans (tab_size f T) (Nat.add_le_add_left (Nat.le_succ _) _)
  | .andG l, T => by
    show tabW (ext (tbL l T).1 (1, 0, (tbL l T).2)) ≤ tabW T + (cL l + 1)
    rw [tabW_ext]; exact Nat.le_trans (tabL_size l T) (Nat.add_le_add_left (Nat.le_succ _) _)
  | .orG l, T => by
    show tabW (ext (tbL l T).1 (2, 0, (tbL l T).2)) ≤ tabW T + (cL l + 1)
    rw [tabW_ext]; exact Nat.le_trans (tabL_size l T) (Nat.add_le_add_left (Nat.le_succ _) _)
  | .modG m l, T => by
    show tabW (ext (tbL l T).1 (3, m, (tbL l T).2)) ≤ tabW T + (cL l + 1)
    rw [tabW_ext]; exact Nat.le_trans (tabL_size l T) (Nat.add_le_add_left (Nat.le_succ _) _)
theorem tabL_size : ∀ (l : AFL) (T : Tab), tabW (tbL l T).1 + lenL (tbL l T).2 ≤ tabW T + cL l
  | .nil, T => Nat.le_succ _
  | .cons f l, T => by
    show tabW (tbL l (tbA f T).1).1 + (lenL (tbL l (tbA f T).1).2 + 1) ≤ tabW T + (cA f + cL l + 1)
    have h1 := tabL_size l (tbA f T).1
    have h2 := tab_size f T
    have h3 := Nat.add_le_add_right (Nat.le_trans h1 (Nat.add_le_add_right h2 _)) 1
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans h3 (Nat.le_of_eq ?_))
    · generalize tabW (tbL l (tbA f T).1).1 = A; generalize lenL (tbL l (tbA f T).1).2 = B; lib_nat
    · generalize tabW T = A; generalize cA f = B; generalize cL l = C; lib_nat
end

theorem tbF_size (F : Nat → AF) : ∀ (k : Nat) (T : Tab), tabW (tbF F k T).1 ≤ tabW T + gsum (fun i => cA (F i)) k
  | 0, T => Nat.le_refl _
  | k + 1, T => by
    show tabW (tbA (F k) (tbF F k T).1).1 ≤ tabW T + (gsum (fun i => cA (F i)) k + cA (F k))
    refine Nat.le_trans (tab_size (F k) _) (Nat.le_trans (Nat.add_le_add_right (tbF_size F k T) _) (Nat.le_of_eq ?_))
    generalize tabW T = A; generalize gsum (fun i => cA (F i)) k = B; generalize cA (F k) = C; lib_nat

theorem tabW_T0 : tabW T0 = 0 := rfl

/-! ## Moduli at most M -/

def fac : Nat → Nat
  | 0 => 1
  | M + 1 => fac M * (M + 1)

/-- **dvd_fac.** 1 <= m <= M implies m divides M!. -/
theorem dvd_fac : ∀ (M m : Nat), 0 < m → m ≤ M → m ∣ fac M
  | 0, m, h0, h => absurd (Nat.lt_of_lt_of_le h0 h) (Nat.lt_irrefl 0)
  | M + 1, m, h0, h => by
    cases Nat.lt_or_ge m (M + 1) with
    | inl l =>
      match dvd_fac M m h0 (Nat.le_of_lt_succ l) with
      | ⟨c, hc⟩ => exact ⟨c * (M + 1), by
          show fac M * (M + 1) = m * (c * (M + 1))
          rw [hc]; generalize m = a; lib_nat⟩
    | inr g =>
      have e : m = M + 1 := Nat.le_antisymm h g
      exact ⟨fac M, by show fac M * (M + 1) = m * fac M; rw [e]; generalize fac M = a; lib_nat⟩

mutual
theorem modP_mono (P P' : Nat → Prop) (h : ∀ m, P m → P' m) : ∀ f : AF, modP P f → modP P' f
  | .var _, _ => True.intro
  | .neg f, hf => modP_mono P P' h f hf
  | .andG l, hf => modPL_mono P P' h l hf
  | .orG l, hf => modPL_mono P P' h l hf
  | .modG m l, hf => ⟨h m hf.1, modPL_mono P P' h l hf.2⟩
theorem modPL_mono (P P' : Nat → Prop) (h : ∀ m, P m → P' m) : ∀ l : AFL, modPL P l → modPL P' l
  | .nil, _ => True.intro
  | .cons f l, hf => ⟨modP_mono P P' h f hf.1, modPL_mono P P' h l hf.2⟩
end

theorem le_fac (M : Nat) : ∀ m, m ≤ M → m = 0 ∨ m ∣ fac M
  | 0, _ => Or.inl rfl
  | m + 1, h => Or.inr (dvd_fac M (m + 1) (Nat.zero_lt_succ m) h)

/-- **comp_of_formsM.** Twenty-five formulas F (5 c + d) of depth at most dd whose moduli are at most M and which
    compute rch x n c d give a CompG (AccG (fac M)) circuit with dd + 2 layers and at most (dd + 1) (2 S) + 25 wires,
    S the sum of cA (F k) over k < 25. -/
theorem comp_of_formsM (M n dd : Nat) (F : Nat → AF) (hn : 0 < n)
    (hd : ∀ k, k < 25 → dpA (F k) ≤ dd) (hm : ∀ k, k < 25 → modP (fun m => m ≤ M) (F k))
    (hv : ∀ c d, c < 5 → d < 5 → ∀ x, evA x (F (5 * c + d)) = rch x n c d) :
    CompG (AccG (fac M)) n (dd + 2) ((dd + 1) * (2 * gsum (fun k => cA (F k)) 25) + 25) := by
  have h := comp_of_forms (fun m => m = 0 ∨ m ∣ fac M) (fac M) n dd F (fun _ h => h) hn hd
    (fun k hk => modP_mono _ _ (fun m hm => le_fac M m hm) (F k) (hm k hk)) hv
  refine w5_monoG (AccG (fac M)) n (dd + 2) _ (dd + 2) _ h (Nat.le_refl _) ?_
  have s := tbF_size F 25 T0
  rw [tabW_T0, Nat.zero_add] at s
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (dd + 1) (Nat.mul_le_mul_left 2 s)) 25

end LibAccFmSize

#print axioms LibAccFmSize.tabW_ext
#print axioms LibAccFmSize.tab_size
#print axioms LibAccFmSize.tabL_size
#print axioms LibAccFmSize.tbF_size
#print axioms LibAccFmSize.tabW_T0
#print axioms LibAccFmSize.dvd_fac
#print axioms LibAccFmSize.modP_mono
#print axioms LibAccFmSize.modPL_mono
#print axioms LibAccFmSize.le_fac
#print axioms LibAccFmSize.comp_of_formsM

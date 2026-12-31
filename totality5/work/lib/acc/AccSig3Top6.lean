/-
  lib/acc/AccSig3Top6.lean — T46 shared library, P vs NP cell 5' (round 706). **Depth-2 MOD_6 circuits deciding
  Sigma_3-SAT.** Weighted gates (S, g) under the b2 template tB: the weighted count splits into a constant plus a
  weighted count on the projected entries (fmW_fill), so (S, g) becomes (pjW tB S, g shifted) with the same top sum
  (topsum_fill); fan-in does not grow and repetition-freeness is kept (tB is injective). Projected large gates
  generate themselves (gen6_self). With top6_gen: a MOD_6-top circuit h (md 6 (topsum y (Cs ++ Cb))) deciding
  Sig3Lang at length |tB|, small gates repetition-free with fan-in <= D and W wires, B = |Cb| large gates of any
  fan-in: n^2 <= 4 M D W + 2 M n, M = 28 (B + 2) (sig3_top6).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3Mod3B
namespace LibAccSig3Top6
set_option autoImplicit false
open LibAccBinCnf (fill fillB)
open LibAccSig3Bin (Sig3Lang encSig3)
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6C (fm topsum Gate)
open LibAccTop6G (getB)
open LibAccTop6W (inS ndS)
open LibAccTop6Wire (wires)
open LibAccTop6LinR (csum)
open LibAccTop6LinRk (gen6 top6_gen)
open LibAccProjG3 (getT getB_fill Inj len_app mem_app_or)
open LibAccB2Proj (encB_fill wfB lang_iff)
open LibAccB2Cnf (cX ctr)
open LibAccB2Inj (inj_tB)
open LibAccSig3Mod3 (tB cX_getB len_fill)
open LibAccSig3Mod3B (ind csum_ind)
open LibMod (md)

def kvW (w : Nat) : Bool ⊕ Nat → Nat
  | .inl b => cond b w 0
  | .inr _ => 0

def pvW (w : Nat) : Bool ⊕ Nat → List (Nat × Nat)
  | .inl _ => []
  | .inr p => [(p, w)]

def kcW (t : List (Bool ⊕ Nat)) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: S => kvW e.2 (getT t e.1) + kcW t S

def pjW (t : List (Bool ⊕ Nat)) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | e :: S => pvW e.2 (getT t e.1) ++ pjW t S

theorem fm_app (x : List Bool) : ∀ a b : List (Nat × Nat), fm x (a ++ b) = fm x a + fm x b
  | [], b => (Nat.zero_add _).symm
  | e :: a, b => by
    show cond (getB x e.1) e.2 0 + fm x (a ++ b) = cond (getB x e.1) e.2 0 + fm x a + fm x b
    rw [fm_app x a b, Nat.add_assoc]

theorem fmW_fill (x : List Bool) (t : List (Bool ⊕ Nat)) : ∀ S : List (Nat × Nat),
    fm (fill (getB x) t) S = kcW t S + fm x (pjW t S)
  | [] => rfl
  | e :: S => by
    show cond (getB (fill (getB x) t) e.1) e.2 0 + fm (fill (getB x) t) S
      = kvW e.2 (getT t e.1) + kcW t S + fm x (pvW e.2 (getT t e.1) ++ pjW t S)
    rw [getB_fill, fmW_fill x t S, fm_app]
    cases getT t e.1 with
    | inl b =>
      show cond b e.2 0 + (kcW t S + fm x (pjW t S)) = cond b e.2 0 + kcW t S + (0 + fm x (pjW t S))
      generalize cond b e.2 0 = a; generalize kcW t S = k; generalize fm x (pjW t S) = w; lib_nat
    | inr p =>
      show cond (getB x p) e.2 0 + (kcW t S + fm x (pjW t S)) = 0 + kcW t S + ((cond (getB x p) e.2 0 + 0) + fm x (pjW t S))
      generalize cond (getB x p) e.2 0 = a; generalize kcW t S = k; generalize fm x (pjW t S) = w; lib_nat

def pgW (t : List (Bool ⊕ Nat)) (g : Gate) : Gate := (pjW t g.1, fun v => g.2 (md 6 (kcW t g.1 + v)))

def pgWL (t : List (Bool ⊕ Nat)) : List Gate → List Gate
  | [] => []
  | g :: C => pgW t g :: pgWL t C

theorem topsum_fill (x : List Bool) (t : List (Bool ⊕ Nat)) : ∀ C : List Gate,
    topsum (fill (getB x) t) C = topsum x (pgWL t C)
  | [] => rfl
  | g :: C => by
    show g.2 (md 6 (fm (fill (getB x) t) g.1)) + topsum (fill (getB x) t) C
      = g.2 (md 6 (kcW t g.1 + md 6 (fm x (pjW t g.1)))) + topsum x (pgWL t C)
    rw [fmW_fill, topsum_fill x t C, LibMod.md_add_r (Nat.succ_pos 5)]

theorem pgWL_app (t : List (Bool ⊕ Nat)) : ∀ A B : List Gate, pgWL t (A ++ B) = pgWL t A ++ pgWL t B
  | [], _ => rfl
  | g :: A, B => congrArg (pgW t g :: ·) (pgWL_app t A B)

theorem len_pvW (w : Nat) : ∀ a : Bool ⊕ Nat, (pvW w a).length ≤ 1
  | .inl _ => Nat.zero_le _
  | .inr _ => Nat.le_refl _

theorem len_pjW (t : List (Bool ⊕ Nat)) : ∀ S : List (Nat × Nat), (pjW t S).length ≤ S.length
  | [] => Nat.le_refl _
  | e :: S => by
    show (pvW e.2 (getT t e.1) ++ pjW t S).length ≤ S.length + 1
    rw [len_app, Nat.add_comm S.length 1]
    exact Nat.add_le_add (len_pvW _ _) (len_pjW t S)

theorem inS_app (u : Nat) : ∀ a b : List (Nat × Nat), inS u (a ++ b) = (inS u a || inS u b)
  | [], _ => rfl
  | e :: a, b => by
    show (Nat.beq e.1 u || inS u (a ++ b)) = ((Nat.beq e.1 u || inS u a) || inS u b)
    rw [inS_app u a b, Bool.or_assoc]

/-- inS u (pjW t S) = true gives a position of S mapped to u. -/
theorem inS_pjW (t : List (Bool ⊕ Nat)) (u : Nat) : ∀ S : List (Nat × Nat), inS u (pjW t S) = true →
    ∃ j, inS j S = true ∧ getT t j = .inr u
  | [], h => Bool.noConfusion h
  | e :: S, h => by
    have h' : inS u (pvW e.2 (getT t e.1) ++ pjW t S) = true := h
    rw [inS_app] at h'
    cases h1 : inS u (pvW e.2 (getT t e.1)) with
    | true =>
      revert h1
      cases ge : getT t e.1 with
      | inl _ => intro h1; exact Bool.noConfusion h1
      | inr p =>
        intro h1
        have hp : (Nat.beq p u || false) = true := h1
        have ep : p = u := by
          cases hb : Nat.beq p u with
          | true => exact LibMod.beq_true hb
          | false => rw [hb] at hp; exact Bool.noConfusion hp
        refine ⟨e.1, ?_, by rw [ge, ep]⟩
        show (Nat.beq e.1 e.1 || inS e.1 S) = true
        rw [LibMod.beq_self]; rfl
    | false =>
      rw [h1] at h'
      obtain ⟨j, hj, ej⟩ := inS_pjW t u S h'
      refine ⟨j, ?_, ej⟩
      show (Nat.beq e.1 j || inS j S) = true
      rw [hj, Bool.or_true]

theorem ndS_pjW (t : List (Bool ⊕ Nat)) (ht : Inj t) : ∀ S : List (Nat × Nat), ndS S → ndS (pjW t S)
  | [], _ => trivial
  | e :: S, ⟨h1, h2⟩ => by
    show ndS (pvW e.2 (getT t e.1) ++ pjW t S)
    cases ge : getT t e.1 with
    | inl _ => exact ndS_pjW t ht S h2
    | inr p =>
      refine ⟨?_, ndS_pjW t ht S h2⟩
      cases hi : inS p (pjW t S) with
      | false => exact hi
      | true =>
        obtain ⟨j, hj, ej⟩ := inS_pjW t p S hi
        have e1 : j = e.1 := ht j e.1 p ej ge
        rw [e1] at hj; rw [hj] at h1; exact Bool.noConfusion h1

theorem wires_le (t : List (Bool ⊕ Nat)) : ∀ C : List Gate, wires (pgWL t C) ≤ wires C
  | [] => Nat.le_refl _
  | g :: C => Nat.add_le_add (len_pjW t g.1) (wires_le t C)

theorem mem_pgWL (t : List (Bool ⊕ Nat)) (g : Gate) : ∀ C : List Gate, g ∈ pgWL t C → ∃ g0, g0 ∈ C ∧ g = pgW t g0
  | [], h => nomatch h
  | g1 :: C, h => by
    cases h with
    | head => exact ⟨g1, List.Mem.head _, rfl⟩
    | tail _ h2 =>
      obtain ⟨g0, h0, e⟩ := mem_pgWL t g C h2
      exact ⟨g0, List.Mem.tail _ h0, e⟩

def nthG : List Gate → Nat → List (Nat × Nat)
  | [], _ => []
  | g :: _, 0 => g.1
  | _ :: C, i + 1 => nthG C i

theorem idxG : ∀ (C : List Gate) (g : Gate), g ∈ C → ∃ i, i < C.length ∧ nthG C i = g.1
  | [], _, h => nomatch h
  | g1 :: C, g, h => by
    cases h with
    | head => exact ⟨0, Nat.succ_pos _, rfl⟩
    | tail _ h2 =>
      obtain ⟨i, hi, e⟩ := idxG C g h2
      exact ⟨i + 1, Nat.succ_lt_succ hi, e⟩

theorem gen6_self (n : Nat) (C : List Gate) : gen6 n C.length (nthG C) C := by
  intro g hg
  obtain ⟨i, hi, e⟩ := idxG C g hg
  exact ⟨ind i, fun x _ => by rw [csum_ind (fun j => fm x (nthG C j)) i C.length hi, e]⟩

theorem len_pgWL (t : List (Bool ⊕ Nat)) : ∀ C : List Gate, (pgWL t C).length = C.length
  | [] => rfl
  | _ :: C => by show (pgWL t C).length + 1 = C.length + 1; rw [len_pgWL t C]

/-- **Depth-2 MOD_6 circuits deciding Sigma_3-SAT: n^2 <= 4 M D W + 2 M n, M = 28 (B + 2).** -/
theorem sig3_top6 (n W D : Nat) (hW : n + 4 ≤ 2 ^ W) (Cs Cb : List Gate) (h : Nat → Bool)
    (hD : ∀ y : List Bool, y.length = (tB W n).length → (h (md 6 (topsum y (Cs ++ Cb))) = true ↔ Sig3Lang y))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (hF : ∀ g, g ∈ Cs → g.1.length ≤ D) :
    n * n ≤ 4 * (28 * (Cb.length + 1 + 1)) * (D * wires Cs) + 2 * (28 * (Cb.length + 1 + 1)) * n := by
  have hm := top6_gen n D (pgWL (tB W n) Cb).length (nthG (pgWL (tB W n) Cb)) (pgWL (tB W n) Cs) (pgWL (tB W n) Cb) h
    (fun x hx => by
      rw [← pgWL_app, ← topsum_fill]
      have hy := hD (fill (getB x) (tB W n)) (len_fill _ _)
      have he : fill (getB x) (tB W n) = encSig3 W (LibAccCoEdCnf.unitX (getB x) n ++ ctr n) := (encB_fill (getB x) n W).symm
      rw [he] at hy
      have hi := lang_iff W _ (wfB (getB x) n W hW)
      have hb := LibAccB2Sig3.sig3_b2 (getB x) n
      rw [he, ← cX_getB x, hx]
      cases e : bit1 (cX (getB x) n) with
      | true => exact hy.2 (hi.2 (hb.2 e))
      | false =>
        cases hv : h (md 6 (topsum (encSig3 W (LibAccCoEdCnf.unitX (getB x) n ++ ctr n)) (Cs ++ Cb))) with
        | false => rfl
        | true => rw [← e]; exact (hb.1 (hi.1 (hy.1 hv))).symm)
    (fun g hg => by
      obtain ⟨g0, h0, e⟩ := mem_pgWL _ g Cs hg
      rw [e]; exact ndS_pjW _ (inj_tB W n) g0.1 (hS g0 h0))
    (fun g hg => by
      obtain ⟨g0, h0, e⟩ := mem_pgWL _ g Cs hg
      rw [e]; exact Nat.le_trans (len_pjW _ g0.1) (hF g0 h0))
    (gen6_self n _)
  rw [len_pgWL] at hm
  refine Nat.le_trans hm (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D (wires_le _ Cs))) _)

end LibAccSig3Top6

#print axioms LibAccSig3Top6.kvW
#print axioms LibAccSig3Top6.pvW
#print axioms LibAccSig3Top6.kcW
#print axioms LibAccSig3Top6.pjW
#print axioms LibAccSig3Top6.fm_app
#print axioms LibAccSig3Top6.fmW_fill
#print axioms LibAccSig3Top6.pgW
#print axioms LibAccSig3Top6.pgWL
#print axioms LibAccSig3Top6.topsum_fill
#print axioms LibAccSig3Top6.pgWL_app
#print axioms LibAccSig3Top6.len_pvW
#print axioms LibAccSig3Top6.len_pjW
#print axioms LibAccSig3Top6.inS_app
#print axioms LibAccSig3Top6.inS_pjW
#print axioms LibAccSig3Top6.ndS_pjW
#print axioms LibAccSig3Top6.wires_le
#print axioms LibAccSig3Top6.mem_pgWL
#print axioms LibAccSig3Top6.nthG
#print axioms LibAccSig3Top6.idxG
#print axioms LibAccSig3Top6.gen6_self
#print axioms LibAccSig3Top6.len_pgWL
#print axioms LibAccSig3Top6.sig3_top6

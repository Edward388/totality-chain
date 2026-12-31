/-
  Line register machines → two-counter machines (Minsky), part 3.
  found/Minsky3 — compiling structured register programs (found/RegComp1:
  inc, dec, seq, while r ≠ 0) on registers below K into two-counter
  programs (found/RegToMu) over the encoding E s K = ∏ m_r^{s r}
  (found/Minsky1) with the gadgets of found/Minsky2: inc r multiplies by m_r,
  dec r divides by m_r when it divides and otherwise does nothing, and
  while r ≠ 0 tests divisibility by m_r (restoring), runs the body and jumps
  back.  Correctness: every run s → s' of the structured program is a run of
  the two-counter program from E s K to E s' K (minsky).  With reg_to_mu the
  μ-recursive program F computes E s K ↦ E s' K (register_to_mu), so
  structured register machines, and with found/TMSim Turing machines, are
  computed by μ-recursive functions.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Minsky2

namespace Found

namespace Mk

open RM RC Rec CT3

/-- the registers used by a program are below K -/
def Uses (K : Nat) : Prog → Prop
  | .inc r => r < K
  | .dec r => r < K
  | .seq p q => Uses K p ∧ Uses K q
  | .loop r p => r < K ∧ Uses K p

def clen : Prog → Nat
  | .inc r => P r + 4
  | .dec r => dtLen (P r) 0
  | .seq p q => clen p + clen q
  | .loop r p => dtLen (P r) (P r) + clen p + 1

def comp : Prog → Nat → List Ins
  | .inc r, a => mulC a (P r)
  | .dec r, a => dtC a (P r) 0 (a + dtLen (P r) 0) (a + dtLen (P r) 0)
  | .seq p q, a => comp p a ++ comp q (a + clen p)
  | .loop r p, a => dtC a (P r) (P r) (a + dtLen (P r) (P r)) (a + dtLen (P r) (P r) + clen p + 1) ++
      (comp p (a + dtLen (P r) (P r)) ++ [.dec1 a a])

theorem len_comp : (p : Prog) → (a : Nat) → len (comp p a) = clen p
  | .inc r, a => by
    show len (ups1 a (a + 1) (P r) ++ mbC (a + P r + 2) (a + P r + 4) 0) + 1 = P r + 4
    rw [len_app, len_ups1, len_mbC]
  | .dec r, a => len_dtC _ _ _ _ _
  | .seq p q, a => by
    show len (comp p a ++ comp q (a + clen p)) = clen p + clen q
    rw [len_app, len_comp p, len_comp q]
  | .loop r p, a => by
    show len (dtC a (P r) (P r) _ _ ++ (comp p _ ++ [.dec1 a a])) = _
    rw [len_app, len_app, len_dtC, len_comp p]
    rfl

theorem reach_eq {prog : List Ins} {c c' c'' : Cf} (h : Reach prog c c') (e : c' = c'') : Reach prog c c'' := e ▸ h

/-- compile correctness -/
theorem comp_ok (K : Nat) {p : Prog} {s s' : Store} (h : Run p s s') :
    ∀ a prog, Uses K p → At prog a (comp p a) → Reach prog ⟨a, E s K, 0⟩ ⟨a + clen p, E s' K, 0⟩ := by
  induction h with
  | @inc r s =>
    intro a prog hu hat
    exact reach_eq (mul_spec prog a (P r) hat (E s K))
      (by rw [E_inc s r K hu]; show _ = (⟨a + (P r + 4), (P r + 1) * E s K, 0⟩ : Cf); rw [Nat.add_assoc])
  | @dec r s =>
    intro a prog hu hat
    match hv : s r with
    | 0 =>
      have e : E (upd s r (0 - 1)) K = E s K :=
        E_congr _ _ K (fun j _ => match Nat.decEq j r with
          | isTrue ej => by rw [ej, upd_eq, hv]
          | isFalse ne => upd_ne s r _ j ne)
      rw [e]
      exact dt_no prog a (P r) 0 _ _ hat (E s K) (E_ndvd s r hv K)
    | v + 1 =>
      show Reach prog _ ⟨_, E (upd s r v) K, 0⟩
      have hd := dt_yes prog a (P r) 0 _ _ hat (E (upd s r v) K)
      rw [← (show E s K = (P r + 1) * E (upd s r v) K from E_dec s r v K hv hu), Nat.one_mul] at hd
      exact hd
  | @seq p q s t u _ _ ih1 ih2 =>
    intro a prog hu hat
    have hs := at_app prog a _ _ hat
    have h2 := hs.2
    rw [len_comp] at h2
    exact reach_eq (rtrans (ih1 a prog hu.1 hs.1) (ih2 (a + clen p) prog hu.2 h2))
      (by show (⟨a + clen p + clen q, _, _⟩ : Cf) = ⟨a + (clen p + clen q), _, _⟩; rw [Nat.add_assoc])
  | @loopZ r p s hz =>
    intro a prog hu hat
    have hs := at_app prog a _ _ hat
    exact reach_eq (dt_no prog a (P r) (P r) _ _ hs.1 (E s K) (E_ndvd s r hz K))
      (by show (⟨a + dtLen (P r) (P r) + clen p + 1, _, _⟩ : Cf) = ⟨a + (dtLen (P r) (P r) + clen p + 1), _, _⟩
          rw [Nat.add_assoc, Nat.add_assoc, Nat.add_assoc])
  | @loopS r p s t u hnz _ _ ih1 ih2 =>
    intro a prog hu hat
    have hs := at_app prog a _ _ hat
    have h2 := hs.2
    rw [len_dtC] at h2
    have hs2 := at_app prog _ _ _ h2
    have h3 := hs2.2
    rw [len_comp] at h3
    match hv : s r with
    | 0 => exact absurd hv hnz
    | v + 1 =>
      have hd := dt_yes prog a (P r) (P r) _ _ hs.1 (E (upd s r v) K)
      rw [← (show E s K = (P r + 1) * E (upd s r v) K from E_dec s r v K hv hu.1)] at hd
      exact rtrans hd (rtrans (ih1 _ prog hu.2 hs2.1) (rtrans (s_dec1z h3.1) (ih2 a prog hu hat)))

/-! ## the whole program -/

theorem fetch_mid : (pre : List Ins) → (i : Ins) → (rest : List Ins) → fetch (pre ++ i :: rest) (len pre) = i
  | [], _, _ => rfl
  | _ :: pre, i, rest => fetch_mid pre i rest

theorem app_assoc' : (l1 l2 l3 : List Ins) → (l1 ++ l2) ++ l3 = l1 ++ (l2 ++ l3)
  | [], _, _ => rfl
  | i :: l1, l2, l3 => congrArg (List.cons i) (app_assoc' l1 l2 l3)

theorem at_prefix : (l pre r : List Ins) → At (pre ++ (l ++ r)) (len pre) l
  | [], _, _ => trivial
  | i :: l, pre, r => ⟨fetch_mid pre i (l ++ r), by
      have := at_prefix l (pre ++ [i]) r
      rw [app_assoc' pre [i] (l ++ r), len_app] at this
      exact this⟩

def prog (p : Prog) : List Ins := comp p 0 ++ [.halt]

/-- Minsky: a structured register machine is simulated by a two-counter machine -/
theorem minsky (K : Nat) (p : Prog) (hu : Uses K p) {s s' : Store} (h : Run p s s') :
    Reach (prog p) ⟨0, E s K, 0⟩ ⟨clen p, E s' K, 0⟩ ∧ fetch (prog p) (clen p) = .halt := by
  have hat : At (prog p) 0 (comp p 0) := at_prefix (comp p 0) [] [.halt]
  refine ⟨reach_eq (comp_ok K h 0 (prog p) hu hat) (by rw [Nat.zero_add]), ?_⟩
  have := fetch_mid (comp p 0) .halt []
  rw [len_comp] at this
  exact this

theorem haltNum_zero : (i : Ins) → haltNum i = 0 → i = .halt
  | .halt, _ => rfl
  | .inc0 _, h => Nat.noConfusion h
  | .inc1 _, h => Nat.noConfusion h
  | .dec0 _ _, h => Nat.noConfusion h
  | .dec1 _ _, h => Nat.noConfusion h

theorem run_stays (pr : List Ins) (c : Cf) (m : Nat) (h : fetch pr (run pr c m).pc = .halt) :
    (k : Nat) → run pr c (m + k) = run pr c m
  | 0 => rfl
  | k + 1 => by
    show step pr (run pr c (m + k)) = _
    rw [run_stays pr c m h k]
    show exec (fetch pr (run pr c m).pc) _ = _
    rw [h]
    rfl

/-- structured register machines → μ-recursive functions, through the two-counter machine -/
theorem register_to_mu (K : Nat) (p : Prog) (hu : Uses K p) {s s' : Store} (h : Run p s s') :
    Ev (F (prog p)) [E s K, 0] (E s' K) := by
  match minsky K p hu h with
  | ⟨⟨t0, ht⟩, hh⟩ =>
    have h0 : hv (prog p) (E s K) 0 t0 = 0 := by
      unfold hv
      rw [ht]
      show haltNum (fetch (prog p) (clen p)) = 0
      rw [hh]
      rfl
    have R := reg_to_mu (prog p) (E s K) 0 t0 h0
    generalize lsearch (prog p) (E s K) 0 0 t0 = m at R
    have hm : m ≤ t0 := (Nat.lt_or_ge t0 m).elim (fun hl => absurd h0 (R.2.2 t0 hl)) id
    obtain ⟨k, hk⟩ := LibGcd.le_dest hm
    have hf : fetch (prog p) (run (prog p) ⟨0, E s K, 0⟩ m).pc = .halt := haltNum_zero _ R.2.1
    have e : run (prog p) ⟨0, E s K, 0⟩ m = ⟨clen p, E s' K, 0⟩ := by
      rw [← run_stays _ _ m hf k, ← hk, ht]
    have R1 := R.1
    rw [e] at R1
    exact R1

end Mk

end Found

#print axioms Found.Mk.len_comp
#print axioms Found.Mk.comp_ok
#print axioms Found.Mk.at_prefix
#print axioms Found.Mk.minsky
#print axioms Found.Mk.run_stays
#print axioms Found.Mk.register_to_mu
#print axioms Found.Mk.reach_eq
#print axioms Found.Mk.fetch_mid
#print axioms Found.Mk.app_assoc'
#print axioms Found.Mk.haltNum_zero

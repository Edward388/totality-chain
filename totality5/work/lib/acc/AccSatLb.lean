/-
  lib/acc/AccSatLb.lean — T46 shared library, P vs NP cell 5' (combination C3d of work/PNP_MAG.md): an unconditional
  lower bound for every language L that decides CNF-SAT on the binary encoding encCnfB (AccBinCnf). If L is correct on
  the instances phi K r ++ unitX x (AccCoEdCnf) and g is an ACC0 formula reading the m = |template| encoding bits, then
    sat_lb    2^(w·K·(K+1)) ≤ 4^(K+1) · (2·(nodes g + 1) + 5)^(3·leaves g)
  (element distinctness on (K+1) blocks of r = w + u bits, AccNechED.ed_lb, through the projection x ↦ encoding,
  AccBinCnf.enc_fill, and AccNechProj.proj_lb). With W = O(log n) the encoding has m = Θ(n log n) bits
  (AccBinLen.len_enc), so formulas for L need m^(2−o(1)) leaves.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBinLen

namespace LibAccSatLb
open Found.Pnp815 LibAccNechAF LibAccNechCount LibAccNechED LibAccNechProj LibAccCoEdCnf LibAccBinCnf

def getT : List (Bool ⊕ Nat) → Nat → Bool ⊕ Nat
  | [], _ => .inl false
  | s :: _, 0 => s
  | _ :: t, i + 1 => getT t i

def tbit : Bool ⊕ Nat → AF
  | .inl true => .andG .nil
  | .inl false => .orG .nil
  | .inr p => .var p

theorem tbit_lit (s : Bool ⊕ Nat) : IsLit (tbit s) := by
  match s with
  | .inl true => exact Or.inr (Or.inr (Or.inl rfl))
  | .inl false => exact Or.inr (Or.inr (Or.inr rfl))
  | .inr p => exact Or.inl ⟨p, rfl⟩

theorem ev_tbit (x : Nat → Bool) (s : Bool ⊕ Nat) : evA x (tbit s) = fillB x s := by
  match s with
  | .inl true => rfl
  | .inl false => rfl
  | .inr p => rfl

theorem get_fill (x : Nat → Bool) : ∀ (t : List (Bool ⊕ Nat)) i, i < t.length → getB (fill x t) i = fillB x (getT t i)
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => rfl
  | _ :: t, i + 1, h => get_fill x t i (Nat.lt_of_succ_lt_succ h)

theorem rd_tmpl (x : Nat → Bool) (t : List (Bool ⊕ Nat)) :
    rdF (fun i => evA x (tbit (getT t i))) t.length = fill x t := by
  have hl : (fill x t).length = t.length := len_map _ t
  have h := rdF_get (fill x t) (fun i => evA x (tbit (getT t i))) (fun i hi => by
    rw [ev_tbit, get_fill x t i (hl ▸ hi)])
  rw [hl] at h; exact h

/-- **SAT lower bound (C3d).** -/
theorem sat_lb (K w u W : Nat) (hw : 0 < w) (hK : 0 < K) (hu : K + 1 ≤ 2 ^ u) (L : List Bool → Bool)
    (hL1 : ∀ x, (∃ α, cnfT α (phi K (w + u) ++ unitX x ((K + 1) * (w + u))) = true) →
      L (encCnfB W (phi K (w + u) ++ unitX x ((K + 1) * (w + u)))) = true)
    (hL2 : ∀ x, L (encCnfB W (phi K (w + u) ++ unitX x ((K + 1) * (w + u)))) = true →
      ∃ α, cnfT α (phi K (w + u) ++ unitX x ((K + 1) * (w + u))) = true)
    (g : AF) (hg : ∀ y, evA y g = L (rdF y (tCnfB W (tmplF K (w + u) ((K + 1) * (w + u)))).length)) :
    2 ^ (w * K * (K + 1)) ≤ 4 ^ (K + 1) * (2 * (ndA g + 1) + 5) ^ (3 * blA (fun _ => true) g) := by
  let t := tCnfB W (tmplF K (w + u) ((K + 1) * (w + u)))
  have key : ∀ x, L (rdF (fun i => evA x (tbit (getT t i))) t.length) =
      L (encCnfB W (phi K (w + u) ++ unitX x ((K + 1) * (w + u)))) := fun x => by
    rw [rd_tmpl, enc_fill]
  exact proj_lb K w u hw hK hu (fun i => tbit (getT t i)) (fun i => tbit_lit _)
    (fun y => evA y (.neg g)) (fun x => by
      show (!evA (fun i => evA x (tbit (getT t i))) g) = edB K (w + u) x
      rw [hg, key]
      cases he : edB K (w + u) x with
      | false =>
        rw [hL1 x (co_ed_complete K (w + u) x he)]; rfl
      | true =>
        cases hl : L (encCnfB W (phi K (w + u) ++ unitX x ((K + 1) * (w + u)))) with
        | false => rfl
        | true =>
          match hL2 x hl with
          | ⟨α, hα⟩ => rw [co_ed_sound K (w + u) x α hα] at he; exact Bool.noConfusion he)
    (.neg g) (fun y => rfl)

end LibAccSatLb

#print axioms LibAccSatLb.tbit_lit
#print axioms LibAccSatLb.ev_tbit
#print axioms LibAccSatLb.get_fill
#print axioms LibAccSatLb.rd_tmpl
#print axioms LibAccSatLb.sat_lb

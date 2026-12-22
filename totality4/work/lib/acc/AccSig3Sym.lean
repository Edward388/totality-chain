/-
  lib/acc/AccSig3Sym.lean — T46 shared library, P vs NP cell 5' (round 55b): the SYM∘AND count for Sig3Lang. A
  projection ρ (each target bit a constant or an input bit) maps a term T to the term of its input variables, dropped
  when some bit is the constant false (alive, varsP); the number of true terms is unchanged (cnt_proj), terms do not
  grow (FanT kept) and there are no more of them. With the co-ED template of AccSig3Bin:
      w·K·(K + 1) ≤ k·|Ts| + W·(K + 1)                                          (sig3_sym)
  for every SYM∘AND circuit with terms of ≤ k variables (2^W > |Ts|) deciding Sig3Lang at the template length.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymAndNech
import lib.acc.AccSig3NoLocal

namespace LibAccSig3Sym
open LibAccMagNof LibAccSymAndNech LibAccBinCnf

variable (ρ : Nat → Bool ⊕ Nat)

def aliveS : Bool ⊕ Nat → Bool
  | .inl b => b
  | .inr _ => true

def alive : List Nat → Bool
  | [] => true
  | j :: T => aliveS (ρ j) && alive T

def varsP : List Nat → List Nat
  | [] => []
  | j :: T => LibAccSig3NoLocal.varsS (ρ j) (varsP T)

theorem ev_proj (x : Nat → Bool) : ∀ T : List Nat, evT (fun j => fillB x (ρ j)) T = (alive ρ T && evT x (varsP ρ T))
  | [] => rfl
  | j :: T => by
    show (fillB x (ρ j) && evT (fun j => fillB x (ρ j)) T) = ((aliveS (ρ j) && alive ρ T) && evT x (LibAccSig3NoLocal.varsS (ρ j) (varsP ρ T)))
    rw [ev_proj x T]
    cases ρ j with
    | inl b => cases b <;> rfl
    | inr p =>
      show (x p && (alive ρ T && evT x (varsP ρ T))) = ((true && alive ρ T) && (x p && evT x (varsP ρ T)))
      cases x p <;> cases alive ρ T <;> rfl

theorem len_varsP : ∀ T : List Nat, (varsP ρ T).length ≤ T.length
  | [] => Nat.le_refl 0
  | j :: T => by
    show (LibAccSig3NoLocal.varsS (ρ j) (varsP ρ T)).length ≤ T.length + 1
    have ih := len_varsP T
    cases ρ j with
    | inl _ => exact Nat.le_succ_of_le ih
    | inr _ => exact Nat.succ_le_succ ih

def pTs : List (List Nat) → List (List Nat)
  | [] => []
  | T :: Ts => cond (alive ρ T) (varsP ρ T :: pTs Ts) (pTs Ts)

theorem cnt_proj (x : Nat → Bool) : ∀ Ts : List (List Nat), cntT (fun j => fillB x (ρ j)) Ts = cntT x (pTs ρ Ts)
  | [] => rfl
  | T :: Ts => by
    show cntT _ Ts + cond (evT (fun j => fillB x (ρ j)) T) 1 0 =
      cntT x (cond (alive ρ T) (varsP ρ T :: pTs ρ Ts) (pTs ρ Ts))
    rw [cnt_proj x Ts, ev_proj]
    cases alive ρ T with
    | true => rfl
    | false => rfl

theorem len_pTs : ∀ Ts : List (List Nat), (pTs ρ Ts).length ≤ Ts.length
  | [] => Nat.le_refl 0
  | T :: Ts => by
    show (cond (alive ρ T) (varsP ρ T :: pTs ρ Ts) (pTs ρ Ts)).length ≤ Ts.length + 1
    cases alive ρ T with
    | true => exact Nat.succ_le_succ (len_pTs Ts)
    | false => exact Nat.le_succ_of_le (len_pTs Ts)

theorem fan_pTs (k : Nat) : ∀ Ts : List (List Nat), FanT k Ts → FanT k (pTs ρ Ts)
  | [], _ => trivial
  | T :: Ts, h => by
    show FanT k (cond (alive ρ T) (varsP ρ T :: pTs ρ Ts) (pTs ρ Ts))
    cases alive ρ T with
    | true => exact ⟨Nat.le_trans (len_varsP ρ T) h.1, fan_pTs k Ts h.2⟩
    | false => exact fan_pTs k Ts h.2

open Found.Pnp815 LibAccNechED LibAccSatLb LibAccSig3Bin in
/-- **Sig3Lang needs many SYM∘AND terms of small fan-in.** -/
theorem sig3_sym (K w u W' k W : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u)
    (hW' : (K + 1) * (w + u) + 7 ≤ 2 ^ W') (L : List Bool → Bool)
    (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true)) (h : Nat → Bool) (Ts : List (List Nat))
    (hk : FanT k Ts) (hW : Ts.length < 2 ^ W)
    (hF : ∀ y, L (rdF y (cst (hdr W') ++ tCnfB W' (tmplS K (w + u) ((K + 1) * (w + u)))).length) = h (cntT y Ts)) :
    w * K * (K + 1) ≤ k * Ts.length + W * (K + 1) := by
  have hs := sym_coed K w u k W hw hu h (pTs (getT (cst (hdr W') ++ tCnfB W' (tmplS K (w + u) ((K + 1) * (w + u))))) Ts)
    (fan_pTs _ k Ts hk) (Nat.lt_of_le_of_lt (len_pTs _ Ts) hW)
    (fun x => by rw [← cnt_proj, ← hF, LibAccSig3NoLocal.tmpl_coed K w u W' hw hW' L hL x])
  exact Nat.le_trans hs (Nat.add_le_add_right (Nat.mul_le_mul_left k (len_pTs _ Ts)) _)

end LibAccSig3Sym

#print axioms LibAccSig3Sym.ev_proj
#print axioms LibAccSig3Sym.len_varsP
#print axioms LibAccSig3Sym.cnt_proj
#print axioms LibAccSig3Sym.len_pTs
#print axioms LibAccSig3Sym.fan_pTs
#print axioms LibAccSig3Sym.sig3_sym

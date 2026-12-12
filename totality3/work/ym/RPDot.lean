/-
  ym/RPDot — T45, G35c: reflection positivity of every nonnegative character combination: for cf ≥ 0 and unit
  quaternions xs, Σ_{x,y} F(x)F(y)·dot m cf (n ↦ χ_n(2x·y)) ≥ 0 (dot m cf f = Σ_i cf_i f(m+i), the form of the
  Migdal-flow weights), and so is the full plaquette weight s·(1 + Σ_{n≥1} cf_n χ_n) for s ≥ 0. Lean 4 core only, no axioms.
-/
import ym.RPChi

namespace RPDot

open DetChain YMChain CxPair

variable {R : Type} (K : CRing R) (O : ORing K) (F : OField.OF K O)

/-- the double sum Σ_x Σ_y F(x)F(y)·k(x,y) -/
def Q (Fx : SU R → R) (xs : List (SU R)) (k : SU R → SU R → R) : R :=
  sumK K (fun x => sumK K (fun y => K.mul (K.mul (Fx x) (Fx y)) (k x y)) xs) xs

theorem Q_add (Fx : SU R → R) (xs : List (SU R)) (k1 k2 : SU R → SU R → R) :
    Q K Fx xs (fun x y => K.add (k1 x y) (k2 x y)) = K.add (Q K Fx xs k1) (Q K Fx xs k2) := by
  unfold Q
  rw [← sumK_add]
  apply sumK_ext; intro x
  rw [← sumK_add]
  apply sumK_ext; intro y
  show K.mul _ (K.add _ _) = K.add _ _; lib_ring

theorem Q_smul (Fx : SU R → R) (xs : List (SU R)) (c : R) (k : SU R → SU R → R) :
    Q K Fx xs (fun x y => K.mul c (k x y)) = K.mul c (Q K Fx xs k) := by
  unfold Q
  rw [mul_sumK]
  apply sumK_ext; intro x
  rw [mul_sumK]
  apply sumK_ext; intro y
  show K.mul _ (K.mul _ _) = K.mul _ (K.mul _ _); lib_ring

theorem szero {A : Type} : ∀ l : List A, sumK K (fun _ => K.zero) l = K.zero
  | [] => rfl
  | _ :: l => by show K.add K.zero (sumK K (fun _ => K.zero) l) = K.zero; rw [szero l, K.zero_add]

theorem Q_zero (Fx : SU R → R) (xs : List (SU R)) : Q K Fx xs (fun _ _ => K.zero) = K.zero := by
  unfold Q
  rw [sumK_ext K _ (fun _ => K.zero) (fun x => by
    rw [sumK_ext K _ (fun _ => K.zero) (fun y => by show K.mul _ K.zero = K.zero; lib_ring) xs]; exact szero K xs) xs]
  exact szero K xs

def chiK (n : Nat) (x y : SU R) : R :=
  ChiBound.c K (K.add (ChiGram.dot4 K (q4 x) (q4 y)) (ChiGram.dot4 K (q4 x) (q4 y))) n

/-- **nonnegative character combinations are reflection positive** -/
theorem rp_dot (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Fx : SU R → R) (xs : List (SU R))
    (hu : ∀ x, memL x xs → snrm K x = K.one) :
    ∀ (m : Nat) (cf : List R), (∀ c, memL c cf → O.le K.zero c) →
      O.le K.zero (Q K Fx xs (fun x y => SU2Char.dot K m cf (fun n => chiK K n x y)))
  | _, [], _ => by
    rw [show (fun (x y : SU R) => SU2Char.dot K _ [] (fun n => chiK K n x y)) = (fun _ _ => K.zero) from rfl, Q_zero]
    exact O.le_refl _
  | m, c :: cf, hc => by
    show O.le K.zero (Q K Fx xs (fun x y => K.add (K.mul c (chiK K m x y)) (SU2Char.dot K (m + 1) cf (fun n => chiK K n x y))))
    rw [Q_add, Q_smul]
    have a := O.mul_nonneg _ _ (hc c (Or.inl rfl)) (RPChi.rp_chi K O F h1 h10 m Fx xs hu)
    have b := rp_dot F h1 h10 Fx xs hu (m + 1) cf (fun c' h' => hc c' (Or.inr h'))
    have := O.add_le_add _ _ _ _ a b
    rw [K.zero_add] at this; exact this

theorem Q_ext (Fx : SU R → R) (xs : List (SU R)) (k1 k2 : SU R → SU R → R) (h : ∀ x y, k1 x y = k2 x y) :
    Q K Fx xs k1 = Q K Fx xs k2 := by
  unfold Q; apply sumK_ext; intro x; apply sumK_ext; intro y; show K.mul _ (k1 x y) = K.mul _ (k2 x y); rw [h]

/-- **the Migdal-flow plaquette weight s + s·Σ_{n≥1} cf_n χ_n is reflection positive** (s ≥ 0, cf ≥ 0) -/
theorem rp_weight (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Fx : SU R → R) (xs : List (SU R))
    (hu : ∀ x, memL x xs → snrm K x = K.one) (s : R) (hs : O.le K.zero s) (cf : List R) (hc : ∀ c, memL c cf → O.le K.zero c) :
    O.le K.zero (Q K Fx xs (fun x y => K.add s (K.mul s (SU2Char.dot K 1 cf (fun n => chiK K n x y))))) := by
  have e : ∀ x y, K.add s (K.mul s (SU2Char.dot K 1 cf (fun n => chiK K n x y)))
      = K.add (K.mul s (chiK K 0 x y)) (K.mul s (SU2Char.dot K 1 cf (fun n => chiK K n x y))) := fun x y => by
    unfold chiK; rw [ChiBound.c0]; lib_ring
  rw [Q_ext K Fx xs _ _ e, Q_add, Q_smul, Q_smul]
  have a := O.mul_nonneg _ _ hs (RPChi.rp_chi K O F h1 h10 0 Fx xs hu)
  have b := O.mul_nonneg _ _ hs (rp_dot K O F h1 h10 Fx xs hu 1 cf hc)
  have := O.add_le_add _ _ _ _ a b
  rw [K.zero_add] at this; exact this

end RPDot

#print axioms RPDot.Q_add
#print axioms RPDot.rp_dot
#print axioms RPDot.rp_weight

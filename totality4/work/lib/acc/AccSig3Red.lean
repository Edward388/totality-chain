/-
  lib/acc/AccSig3Red.lean — T46 shared library, P vs NP cell 5' (round 50a, W16 for Sig3Lang): no short local
  reduction from Sig3Lang to a language with a small local formula. A reduction σ gives each output bit j as a gate
  σ j = (S_j, h_j) reading |S_j| ≤ c input bits. Composing σ into an AND of gates (T, Q) of fan-in ℓ gives an AND of
  gates (S_T, Q ∘ decode) of fan-in ≤ ℓ·c (compG, ev_comp, fan_comp). With AccSig3NoLocal.sig3_no_local:
      w·K·(K + 1) ≤ (ℓc)·((ℓc)·t) + K + 1                        (sig3_red_no)
  for every target language with an AND of t gates of fan-in ℓ (one oracle per gate) and every such reduction
  from Sig3Lang at the template length. With MCSP's local formula (t ≈ N, ℓ = N^{1/c'}) and N = m^{1+o(1)}, the
  output bits need c ≥ m^{1/2 − 1/c' − o(1)} input bits: no short reduction of small locality.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSig3NoLocal

namespace LibAccSig3Red
open LibAccLocGen

def tk : Nat → List Bool → List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, b :: bs => b :: tk n bs

def dr : Nat → List Bool → List Bool
  | 0, bs => bs
  | _ + 1, [] => []
  | n + 1, _ :: bs => dr n bs

theorem tk_app : ∀ a b : List Bool, tk a.length (a ++ b) = a
  | [], _ => rfl
  | x :: a, b => congrArg (x :: ·) (tk_app a b)

theorem dr_app : ∀ a b : List Bool, dr a.length (a ++ b) = b
  | [], _ => rfl
  | _ :: a, b => dr_app a b

theorem vmap_app (x : Nat → Bool) : ∀ S S' : List Nat, vmap x (S ++ S') = vmap x S ++ vmap x S'
  | [], _ => rfl
  | i :: S, S' => congrArg (x i :: ·) (vmap_app x S S')

theorem len_vmap (x : Nat → Bool) : ∀ S : List Nat, (vmap x S).length = S.length
  | [] => rfl
  | _ :: S => congrArg (· + 1) (len_vmap x S)

theorem len_ap : ∀ a b : List Nat, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_ap a b, Nat.add_right_comm]

variable (σ : Nat → Gate)

def cat : List Nat → List Nat
  | [] => []
  | j :: T => (σ j).1 ++ cat T

def dec : List Nat → List Bool → List Bool
  | [], _ => []
  | j :: T, bs => (σ j).2 (tk (σ j).1.length bs) :: dec T (dr (σ j).1.length bs)

/-- the output string of the reduction on x. -/
def yOf (x : Nat → Bool) (j : Nat) : Bool := (σ j).2 (vmap x (σ j).1)

theorem dec_vmap (x : Nat → Bool) : ∀ T : List Nat, dec σ T (vmap x (cat σ T)) = vmap (yOf σ x) T
  | [] => rfl
  | j :: T => by
    show (σ j).2 (tk (σ j).1.length (vmap x ((σ j).1 ++ cat σ T))) ::
        dec σ T (dr (σ j).1.length (vmap x ((σ j).1 ++ cat σ T))) = (σ j).2 (vmap x (σ j).1) :: vmap (yOf σ x) T
    have hl : (σ j).1.length = (vmap x (σ j).1).length := (len_vmap x _).symm
    rw [vmap_app, hl, tk_app, dr_app, dec_vmap x T]

def compG (g : Gate) : Gate := (cat σ g.1, fun bs => g.2 (dec σ g.1 bs))

def compGs : List Gate → List Gate
  | [] => []
  | g :: Gs => compG σ g :: compGs Gs

theorem ev_comp (x : Nat → Bool) : ∀ Gs : List Gate, evGs x (compGs σ Gs) = evGs (yOf σ x) Gs
  | [] => rfl
  | g :: Gs => by
    show (g.2 (dec σ g.1 (vmap x (cat σ g.1))) && evGs x (compGs σ Gs)) = (g.2 (vmap (yOf σ x) g.1) && evGs (yOf σ x) Gs)
    rw [dec_vmap, ev_comp x Gs]

theorem len_cat (c : Nat) (hc : ∀ j, (σ j).1.length ≤ c) : ∀ T : List Nat, (cat σ T).length ≤ T.length * c
  | [] => Nat.zero_le _
  | j :: T => by
    show ((σ j).1 ++ cat σ T).length ≤ (T.length + 1) * c
    rw [len_ap, Nat.succ_mul, Nat.add_comm (T.length * c) c]
    exact Nat.add_le_add (hc j) (len_cat c hc T)

theorem fan_comp (c ℓ : Nat) (hc : ∀ j, (σ j).1.length ≤ c) : ∀ Gs : List Gate, FanLe ℓ Gs → FanLe (ℓ * c) (compGs σ Gs)
  | [], _ => trivial
  | g :: Gs, h => ⟨Nat.le_trans (len_cat σ c hc g.1) (Nat.mul_le_mul_right c h.1), fan_comp c ℓ hc Gs h.2⟩

theorem len_compGs : ∀ Gs : List Gate, (compGs σ Gs).length = Gs.length
  | [] => rfl
  | _ :: Gs => congrArg (· + 1) (len_compGs Gs)

open Found.Pnp815 LibAccNechED LibAccBinCnf LibAccSig3Bin in
/-- **No short local reduction from Sig3Lang to a locally computable language.** -/
theorem sig3_red_no (K w u W c ℓ : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u)
    (hW : (K + 1) * (w + u) + 7 ≤ 2 ^ W) (L : List Bool → Bool)
    (hL : ∀ y, (L y = true → Sig3Lang y) ∧ (Sig3Lang y → L y = true))
    (hc : ∀ j, (σ j).1.length ≤ c) (Lt : (Nat → Bool) → Bool) (Gs : List Gate) (hf : FanLe ℓ Gs)
    (hGs : ∀ y, evGs y Gs = Lt y)
    (hred : ∀ x, Lt (yOf σ x) = L (rdF x (cst (hdr W) ++ tCnfB W (tmplS K (w + u) ((K + 1) * (w + u)))).length)) :
    w * K * (K + 1) ≤ (ℓ * c) * ((ℓ * c) * Gs.length) + (K + 1) := by
  have h := LibAccSig3NoLocal.sig3_no_local K w u W (ℓ * c) hw hu hW L hL (compGs σ Gs) (fan_comp σ c ℓ hc Gs hf)
    (fun y => by rw [ev_comp, hGs, hred])
  rw [len_compGs] at h
  exact h

end LibAccSig3Red

#print axioms LibAccSig3Red.tk_app
#print axioms LibAccSig3Red.dr_app
#print axioms LibAccSig3Red.vmap_app
#print axioms LibAccSig3Red.len_vmap
#print axioms LibAccSig3Red.len_ap
#print axioms LibAccSig3Red.dec_vmap
#print axioms LibAccSig3Red.ev_comp
#print axioms LibAccSig3Red.len_cat
#print axioms LibAccSig3Red.fan_comp
#print axioms LibAccSig3Red.len_compGs
#print axioms LibAccSig3Red.sig3_red_no

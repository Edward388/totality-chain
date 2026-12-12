/-
  ym/PlaqCert — T27, cycle 59 (general R×T certificates, step 4): which plaquettes a half-space certificate sees.
  Certificate (i, j): the direction-1 links (u, 1) with u₀ ≤ i and u₁ = j (all other coordinates free). The plaquette
  (v, μ, ν), μ < ν, has links (v, μ), (v + e_ν, μ), (v, ν), (v + e_μ, ν).
    pl_odd    an odd number of its links are certificate links ⇒ (μ, ν) = (0, 1), v₀ = i, v₁ = j
  so each plaquette is seen oddly by at most one certificate (the column over the square (v₀, v₁)).
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.LatList

namespace PlaqCert

def c0 : List Nat → Nat
  | [] => 0
  | x :: _ => x

def c1 : List Nat → Nat
  | [] => 0
  | _ :: u => c0 u

def shiftC : List Nat → Nat → List Nat
  | [], _ => []
  | x :: u, 0 => (x + 1) :: u
  | x :: u, k + 1 => x :: shiftC u k

def certP (i j : Nat) (u : List Nat) (μ : Nat) : Bool := (μ == 1) && (Nat.ble (c0 u) i && (c1 u == j))

theorem c0_s1 (k : Nat) : ∀ v, c0 (shiftC v (k + 1)) = c0 v
  | [] => rfl
  | _ :: _ => rfl

theorem c1_s2 (k : Nat) : ∀ v, c1 (shiftC v (k + 2)) = c1 v
  | [] => rfl
  | _ :: u => c0_s1 k u

theorem c1_s0 : ∀ v, c1 (shiftC v 0) = c1 v
  | [] => rfl
  | _ :: _ => rfl

theorem c0_s0 : ∀ v, v ≠ [] → c0 (shiftC v 0) = c0 v + 1
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem ble_of_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => ble_of_le a b (Nat.le_of_succ_le_succ h)

theorem cert_dir (i j : Nat) (u : List Nat) (k : Nat) : certP i j u (k + 2) = false := rfl
theorem cert_dir0 (i j : Nat) (u : List Nat) : certP i j u 0 = false := rfl

/-- **A plaquette sees certificate (i, j) oddly only if it is the xy-plaquette at (i, j).** -/
theorem pl_odd (i j : Nat) (v : List Nat) (hv : v ≠ []) : ∀ (μ ν : Nat), μ + 1 ≤ ν →
    xor (xor (certP i j v μ) (certP i j (shiftC v ν) μ)) (xor (certP i j v ν) (certP i j (shiftC v μ) ν)) = true →
    μ = 0 ∧ ν = 1 ∧ c0 v = i ∧ c1 v = j
  | 0, 0, hμν, _ => nomatch hμν
  | 0, 1, _, h => by
    have e : certP i j (shiftC v 0) 1 = (Nat.ble (c0 v + 1) i && (c1 v == j)) := by
      show ((1 == 1) && (Nat.ble (c0 (shiftC v 0)) i && (c1 (shiftC v 0) == j))) = _
      rw [c0_s0 v hv, c1_s0]; rfl
    rw [cert_dir0, cert_dir0, e] at h
    have h' : xor (xor false false) (xor (Nat.ble (c0 v) i && (c1 v == j)) (Nat.ble (c0 v + 1) i && (c1 v == j))) = true := h
    generalize ha : c0 v = a at h'
    cases hA : Nat.ble a i <;> cases hB : Nat.ble (a + 1) i <;> cases hE : (c1 v == j) <;> rw [hA, hB, hE] at h' <;>
      first
      | exact absurd h' (fun c => Bool.noConfusion c)
      | skip
    · exact absurd (ble_of_le a i (Nat.le_trans (Nat.le_succ a) (Box3Area.ble_le _ _ hB))) (by rw [hA]; exact fun c => Bool.noConfusion c)
    · refine ⟨rfl, rfl, ?_, Box3Area.beq_nat _ _ hE⟩
      rcases Nat.lt_or_eq_of_le (Box3Area.ble_le _ _ hA) with l | e
      · exact absurd (ble_of_le _ _ l) (by rw [hB]; exact fun c => Bool.noConfusion c)
      · exact e
  | 0, k + 2, _, h => by
    rw [cert_dir0, cert_dir0, cert_dir, cert_dir] at h
    exact absurd h (fun c => Bool.noConfusion c)
  | 1, 0, hμν, _ => nomatch hμν
  | 1, 1, hμν, _ => absurd hμν (Nat.lt_irrefl 1)
  | 1, k + 2, _, h => by
    have e : certP i j (shiftC v (k + 2)) 1 = certP i j v 1 := by
      show ((1 == 1) && (Nat.ble (c0 (shiftC v (k + 2))) i && (c1 (shiftC v (k + 2)) == j))) = _
      rw [c0_s1 (k + 1) v, c1_s2 k v]; rfl
    rw [e, cert_dir, cert_dir] at h
    cases hc : certP i j v 1 <;> rw [hc] at h <;> exact absurd h (fun c => Bool.noConfusion c)
  | m + 2, ν, hμν, h => by
    cases ν with
    | zero => exact nomatch hμν
    | succ ν =>
      cases ν with
      | zero => exact absurd (Nat.le_of_succ_le_succ hμν) (fun c => nomatch c)
      | succ ν =>
        rw [cert_dir, cert_dir, cert_dir, cert_dir] at h
        exact absurd h (fun c => Bool.noConfusion c)

end PlaqCert

#print axioms PlaqCert.c0
#print axioms PlaqCert.c1
#print axioms PlaqCert.shiftC
#print axioms PlaqCert.certP
#print axioms PlaqCert.c0_s1
#print axioms PlaqCert.c1_s2
#print axioms PlaqCert.c1_s0
#print axioms PlaqCert.c0_s0
#print axioms PlaqCert.ble_of_le
#print axioms PlaqCert.cert_dir
#print axioms PlaqCert.cert_dir0
#print axioms PlaqCert.pl_odd

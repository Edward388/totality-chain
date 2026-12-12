/-
  ym/CertIdx — T27, cycle 61 (general R×T certificates, step 6): certificate index lists.
    encV_lt, encL_lt     link indices of the box n^k (directions < d) are < d · n^k
    certList n i j k     the certificate links (x :: j :: u, 1), x ≤ i, u ∈ verts n k
    memB_cert            for a valid link ℓ of the box n^(k+2): memB (index ℓ) (indices of certList) = certP i j ℓ
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.LoopCert

namespace CertIdx

open YMChain LatEnc LatList PlaqCert S2cFinal AnimalSum

theorem encV_lt (n : Nat) : ∀ v : List Nat, allLt n v → encV n v + 1 ≤ n ^ v.length
  | [], _ => Nat.le_refl 1
  | x :: v, h => by
    show x + n * encV n v + 1 ≤ n ^ v.length * n
    have ih := encV_lt n v h.2
    have h1 : x + n * encV n v + 1 ≤ n + n * encV n v := by
      have := Nat.add_le_add_right h.1 (n * encV n v)
      rw [show x + 1 + n * encV n v = x + n * encV n v + 1 by lib_nat] at this
      exact this
    have h2 : n + n * encV n v = n * (encV n v + 1) := by lib_nat
    rw [h2] at h1
    rw [Nat.mul_comm (n ^ v.length) n]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left n ih)

theorem encL_lt (n d : Nat) (v : List Nat) (μ : Nat) (hv : allLt n v) (hμ : μ + 1 ≤ d) :
    encL n d v μ + 1 ≤ d * n ^ v.length := by
  show μ + d * encV n v + 1 ≤ d * n ^ v.length
  have h1 : μ + d * encV n v + 1 ≤ d * (encV n v + 1) := by
    have := Nat.add_le_add_right hμ (d * encV n v)
    rw [show μ + 1 + d * encV n v = μ + d * encV n v + 1 by lib_nat, show d + d * encV n v = d * (encV n v + 1) by lib_nat] at this
    exact this
  exact Nat.le_trans h1 (Nat.mul_le_mul_left d (encV_lt n v hv))

def certList (n i j k : Nat) : List (List Nat × Nat) :=
  bindL (upto (i + 1)) (fun x => (verts n k).map (fun u => (x :: j :: u, 1)))

def enc (n d : Nat) (l : List Nat × Nat) : Nat := encL n d l.1 l.2

theorem certList_valid (n d i j k : Nat) (hi : i + 1 ≤ n) (hj : j + 1 ≤ n) (hd : 2 ≤ d) :
    ∀ m, memL m (certList n i j k) → validL n d (k + 2) m := by
  intro m hm
  obtain ⟨x, hx, hm'⟩ := mem_bindL_inv _ m _ hm
  obtain ⟨u, hu, eu⟩ := mem_map_inv _ m _ hm'
  rw [← eu]
  have r := verts_valid n k u hu
  exact ⟨congrArg (fun t => t + 2) r.1, ⟨Nat.le_trans (upto_lt _ x hx) hi, ⟨hj, r.2⟩⟩, hd⟩

/-- **For a valid link ℓ: its index is a certificate index iff certP holds.** -/
theorem memB_cert (n d i j k : Nat) (hi : i + 1 ≤ n) (hj : j + 1 ≤ n) (hd : 2 ≤ d)
    (ℓ : List Nat × Nat) (hℓ : validL n d (k + 2) ℓ) :
    memB (enc n d ℓ) ((certList n i j k).map (enc n d)) = certP i j ℓ.1 ℓ.2 := by
  obtain ⟨v, μ⟩ := ℓ
  obtain ⟨hl, hv, hμ⟩ := hℓ
  cases v with
  | nil => exact nomatch hl
  | cons x v =>
  cases v with
  | nil => exact nomatch (Nat.succ.inj hl)
  | cons y u =>
  cases hc : certP i j (x :: y :: u) μ
  · cases hm : memB (enc n d (x :: y :: u, μ)) ((certList n i j k).map (enc n d))
    · rfl
    · have hmem := memB_enc n d (k + 2) (x :: y :: u, μ) ⟨hl, hv, hμ⟩ (certList n i j k)
        (certList_valid n d i j k hi hj hd) hm
      obtain ⟨x', hx', hm'⟩ := mem_bindL_inv _ _ _ hmem
      obtain ⟨u', _, eu⟩ := mem_map_inv _ _ _ hm'
      have e1 : x' = x := congrArg (fun t : List Nat × Nat => c0 t.1) eu
      have e2 : j = y := congrArg (fun t : List Nat × Nat => c1 t.1) eu
      have e3 : 1 = μ := congrArg (fun t : List Nat × Nat => t.2) eu
      rw [← e1, ← e2, ← e3] at hc
      have : certP i j (x' :: j :: u) 1 = true := by
        show (Nat.ble x' i && (j == j)) = true
        rw [ble_of_le x' i (Nat.le_of_succ_le_succ (upto_lt _ x' hx')), SparseDot.beq_self]; rfl
      rw [this] at hc
      exact absurd hc (fun c => Bool.noConfusion c)
  · have hc' : ((μ == 1) && (Nat.ble x i && (y == j))) = true := hc
    have hμ1 : μ = 1 := Box3Area.beq_nat _ _ (AnimalTouch.and_l _ _ hc')
    have hxi : x ≤ i := Box3Area.ble_le _ _ (AnimalTouch.and_l _ _ (AnimalTouch.and_r _ _ hc'))
    have hyj : y = j := Box3Area.beq_nat _ _ (AnimalTouch.and_r _ _ (AnimalTouch.and_r _ _ hc'))
    apply memB_of (enc n d)
    rw [hμ1, hyj]
    exact mem_bindL _ (x :: j :: u, 1) x
      (mem_map (fun u => (x :: j :: u, 1)) u _ (mem_verts n k u (Nat.succ.inj (Nat.succ.inj hl)) hv.2.2))
      _ (mem_upto _ x (Nat.succ_le_succ hxi))

end CertIdx

#print axioms CertIdx.encV_lt
#print axioms CertIdx.encL_lt
#print axioms CertIdx.certList
#print axioms CertIdx.enc
#print axioms CertIdx.certList_valid
#print axioms CertIdx.memB_cert

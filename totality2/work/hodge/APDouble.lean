/-
  hodge/APDouble.lean — T41 cycle 286 (goal G29): for every d ∣ m (m = 2h even), every a with 0 < da < h, the
  character AP_d(a) + (da + m/2, m − 2da) = [a, a + q, …, a + (d−1)q, da + h, w]  (q = m/d, 2da + w = m)
  is balanced. d = 4 is the first pair family (APPair); d = 2 gives length 4 (surfaces, where Lefschetz (1,1) applies).

  Lean 4 core plus hodge/StdGeneral (t_sum, tsum_j, two_sum: Σ_k ⟨t(a + kq)⟩ = Σ_j (r + jq)), hodge/DupTriple
  (tsum_dup), hodge/UnitInv (inverse), hodge/UnitMul (gcd_dvd), hodge/APPair1 (dvd_gcd), hodge/TwistBal
  (all_fr_intro), ESChain (rem_eq_mod), lib/Semi (lib_nat). Per unit t: the AP contributes ⟨t·da⟩ + (d−1)m/2,
  the pair ⟨t(da + h)⟩ + ⟨tw⟩ = 3h − ⟨t·da⟩; total (d + 2)·m/2.
    apL, tsum_append, tsum_apL      the AP as a list, and its t-sum as sumTo
    unit_d                          a unit of m = dq is a unit of d
    ap_double_bal                   the theorem
-/
import hodge.DupTriple
import hodge.StdGeneral

namespace APDouble
open FTAChain FrobChain QRChain ESChain StdGeneral
open ModHand HalfGeneral Indecomp GcdHand APPair APPairIrrGen APPairGen TwistBal UnitMul UnitInv DupTriple

def apL (d a q : Nat) : List Nat := (List.range d).map (fun k => a + k * q)

theorem tsum_append (m t : Nat) : ∀ A B : List Nat, tsum m t (A ++ B) = tsum m t A + tsum m t B
  | [], B => (Nat.zero_add _).symm
  | x :: A, B => by
    show (t * x) % m + tsum m t (A ++ B) = ((t * x) % m + tsum m t A) + tsum m t B
    rw [tsum_append m t A B, Nat.add_assoc]

theorem map_append' {α β : Type} (f : α → β) : ∀ A B : List α, (A ++ B).map f = A.map f ++ B.map f
  | [], _ => rfl
  | x :: A, B => by show f x :: (A ++ B).map f = f x :: (A.map f ++ B.map f); rw [map_append' f A B]

theorem tsum_apL (m t a q : Nat) : ∀ n, tsum m t (apL n a q) = sumTo n (fun k => (t * (a + k * q)) % m)
  | 0 => rfl
  | n + 1 => by
    unfold apL
    rw [range_succ', map_append', tsum_append]
    show tsum m t (apL n a q) + ((t * (a + n * q)) % m + 0) = _
    rw [tsum_apL m t a q n]; rfl

theorem sumTo_congr (f g : Nat → Nat) (h : ∀ k, f k = g k) : ∀ n, sumTo n f = sumTo n g
  | 0 => rfl
  | n + 1 => by show sumTo n f + f n = sumTo n g + g n; rw [sumTo_congr f g h n, h n]

theorem len_apL (d a q : Nat) : (apL d a q).length = d := by
  unfold apL; rw [length_map']
  induction d with
  | zero => rfl
  | succ d ih => rw [range_succ']; exact (show (List.range d ++ [d]).length = d + 1 from by
      have e : ∀ L : List Nat, (L ++ [d]).length = L.length + 1 := by
        intro L; induction L with
        | nil => rfl
        | cons x L ihL => show (L ++ [d]).length + 1 = L.length + 1 + 1; rw [ihL]
      rw [e, ih])

/-- A unit of m = d q is a unit of d. -/
theorem unit_d (t d q : Nat) (hg : Nat.gcd t (d * q) = 1) : Nat.gcd t d = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := gcd_dvd t d
  generalize Nat.gcd t d = g at hi hj ⊢
  have ⟨c, hc⟩ := APPair1.dvd_gcd g t (d * q) ⟨i, hi⟩ ⟨j * q, by rw [hj]; lib_nat⟩
  rw [hg] at hc
  exact one_of_dvd_one g c hc

/-- **AP_d(a) + (da + m/2, m − 2da) is balanced.** (d = d″ + 2, q = q′ + 1, m = dq = 2h, 0 < da < h, 2da + w = 2h) -/
theorem ap_double_bal (d'' q' h a w : Nat) (hm : (d'' + 1 + 1) * (q' + 1) = h + h)
    (ha : 0 < (d'' + 1 + 1) * a) (hah : (d'' + 1 + 1) * a < h)
    (hw : (d'' + 1 + 1) * a + (d'' + 1 + 1) * a + w = h + h) :
    bal (h + h) (apL (d'' + 1 + 1) a (q' + 1) ++ [(d'' + 1 + 1) * a + h, w]) = true := by
  have hh : 0 < h := Nat.lt_of_le_of_lt (Nat.zero_le _) hah
  have hM0 : 0 < h + h := Nat.lt_of_lt_of_le hh (Nat.le_add_right h h)
  have hMM : (d'' + 1 + 1) * (q' + 1) = ((d'' + 1) * (q' + 1) + q') + 1 := by lib_nat
  unfold bal FermatPrime.units
  apply all_fr_intro
  intro t _ hp
  have hg := Nat.eq_of_beq_eq_true hp
  have ht : isOdd t = true := unit_isOdd h t hg
  -- inverse of t mod d
  have hgd : Nat.gcd t (d'' + 1 + 1) = 1 := unit_d t _ (q' + 1) (by rw [hm]; exact hg)
  have ⟨v, hv⟩ := inverse t d'' hgd
  have ht' : rem ((d'' + 1) + 1) (v * t) = 1 := by rw [rem_eq_mod]; exact hv
  -- x0 = ⟨ta⟩_m = r + s q
  have ⟨s, hs⟩ := decomp ((t * a) % (h + h)) (q' + 1) (Nat.succ_pos q')
  generalize hr : ((t * a) % (h + h)) % (q' + 1) = r at hs
  have hrq : r < q' + 1 := hr ▸ Nat.mod_lt _ (Nat.succ_pos q')
  have hx : rem ((d'' + 1 + 1) * (q' + 1)) (t * a) = r + s * (q' + 1) := by
    rw [hMM, rem_eq_mod, ← hMM, hm, hs, Nat.mul_comm (q' + 1) s]
  have ts := t_sum (d'' + 1) q' t v a r s (Nat.succ_pos d'') ht' hx hrq
  rw [tsum_j] at ts
  -- the AP part as tsum
  have hap : tsum (h + h) t (apL (d'' + 1 + 1) a (q' + 1))
      = (d'' + 1 + 1) * r + (q' + 1) * sumTo (d'' + 1 + 1) (fun j => j) := by
    rw [tsum_apL, ← ts, ← hm]
    apply sumTo_congr
    intro k
    rw [hMM, rem_eq_mod]
  -- ⟨t·da⟩ = d r
  have hdr : (t * ((d'' + 1 + 1) * a)) % (h + h) = (d'' + 1 + 1) * r := by
    have ⟨k, hk⟩ := decomp (t * a) (h + h) hM0
    have ⟨e, he⟩ := Nat.le.dest hrq
    apply mod_rep _ _ _ (s + (d'' + 1 + 1) * k)
    · rw [← hm, ← he]
      show (d'' + 1 + 1) * r < (d'' + 1 + 1) * (r + 1 + e)
      rw [show (d'' + 1 + 1) * (r + 1 + e) = (d'' + 1 + 1) * r + (d'' + 1 + 1 + (d'' + 1 + 1) * e) by lib_nat]
      exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_add_right _ _))
    · rw [show t * ((d'' + 1 + 1) * a) = (d'' + 1 + 1) * (t * a) by lib_nat, hk, hs, ← hm]
      lib_nat
  -- the pair: ⟨t·da⟩ + ⟨t(da + h)⟩ + ⟨tw⟩ = 3h
  have hnd : (t * ((d'' + 1 + 1) * a)) % h ≠ 0 := by
    intro z
    have ⟨N, hN⟩ := decomp (t * ((d'' + 1 + 1) * a)) h hh
    rw [z, Nat.zero_add] at hN
    have ⟨k, hk⟩ := euclid t (h + h) h ((d'' + 1 + 1) * a) hg ⟨N, hN⟩ ⟨2 * ((d'' + 1 + 1) * a), by lib_nat⟩
    exact not_dvd_small h _ k ha hah hk
  have hdup := tsum_dup h ((d'' + 1 + 1) * a) w t hh hw ht hnd
  rw [hdr] at hdup
  -- assemble
  show Nat.beq (tsum (h + h) t (apL (d'' + 1 + 1) a (q' + 1) ++ [(d'' + 1 + 1) * a + h, w])
      + tsum (h + h) t (apL (d'' + 1 + 1) a (q' + 1) ++ [(d'' + 1 + 1) * a + h, w]))
    ((apL (d'' + 1 + 1) a (q' + 1) ++ [(d'' + 1 + 1) * a + h, w]).length * (h + h)) = true
  have hlen : (apL (d'' + 1 + 1) a (q' + 1) ++ [(d'' + 1 + 1) * a + h, w]).length = d'' + 1 + 1 + 2 := by
    have e : ∀ L : List Nat, (L ++ [(d'' + 1 + 1) * a + h, w]).length = L.length + 2 := by
      intro L; induction L with
      | nil => rfl
      | cons x L ihL => show (L ++ _).length + 1 = L.length + 1 + 2; rw [ihL]
    rw [e, len_apL]
  rw [hlen, tsum_append, hap]
  show Nat.beq ((d'' + 1 + 1) * r + (q' + 1) * sumTo (d'' + 1 + 1) (fun j => j)
      + ((t * ((d'' + 1 + 1) * a + h)) % (h + h) + ((t * w) % (h + h) + 0))
      + ((d'' + 1 + 1) * r + (q' + 1) * sumTo (d'' + 1 + 1) (fun j => j)
      + ((t * ((d'' + 1 + 1) * a + h)) % (h + h) + ((t * w) % (h + h) + 0))))
    ((d'' + 1 + 1 + 2) * (h + h)) = true
  have two := two_sum (d'' + 1 + 1)
  generalize sumTo (d'' + 1 + 1) (fun j => j) = S at two ⊢
  generalize (t * ((d'' + 1 + 1) * a + h)) % (h + h) = P at hdup ⊢
  generalize (t * w) % (h + h) = W at hdup ⊢
  have goal : (d'' + 1 + 1) * r + (q' + 1) * S + (P + (W + 0)) + ((d'' + 1 + 1) * r + (q' + 1) * S + (P + (W + 0)))
      = (d'' + 1 + 1 + 2) * (h + h) := by
    have e1 : (d'' + 1 + 1) * r + (q' + 1) * S + (P + (W + 0)) + ((d'' + 1 + 1) * r + (q' + 1) * S + (P + (W + 0)))
        = ((d'' + 1 + 1) * r + (P + W)) + ((d'' + 1 + 1) * r + (P + W)) + (q' + 1) * (S + S) := by lib_nat
    have e2 : (d'' + 1 + 1 + 2) * (h + h) = (h + h + h) + (h + h + h) + (q' + 1) * (S + S) := by
      have e3 : (d'' + 1 + 1) * (h + h) = (q' + 1) * (S + S + (d'' + 1 + 1)) := by
        rw [two, ← hm]; lib_nat
      rw [show (d'' + 1 + 1 + 2) * (h + h) = (d'' + 1 + 1) * (h + h) + (h + h) + (h + h) by lib_nat, e3,
        show (q' + 1) * (S + S + (d'' + 1 + 1)) = (q' + 1) * (S + S) + (d'' + 1 + 1) * (q' + 1) by lib_nat, hm]
      lib_nat
    rw [e1, e2, hdup]
  rw [goal]; exact beq_self _

end APDouble

#print axioms APDouble.tsum_apL
#print axioms APDouble.unit_d
#print axioms APDouble.ap_double_bal

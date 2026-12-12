/-
  ym/FlatLen — T27, cycle 78 (two-sided area law, step 4): the flat surface has exactly RT plaquettes.
    grid R T r          [x :: y :: r : x < R, y < T]  (length RT)
    cnt_grid            each flat corner occurs once in the grid
    swap_cnt            Σ_{v∈A} #{u ∈ B : q v u} = Σ_{u∈B} #{v ∈ A : q v u}
    len_FV              |FV| = RT
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.FlatPE

namespace FlatLen

open YMChain LatEnc LatList PlaqCert LoopCert BoxPlaq BoxDeg VertCnt PairSum PlaqDot FlatCnt FlatBd AreaRT S2cFinal AnimalSum

def grid (R T : Nat) (r : List Nat) : List (List Nat) := bindL (upto R) (fun x => (upto T).map (fun y => x :: y :: r))

theorem len_grid (R T : Nat) (r : List Nat) : (grid R T r).length = R * T := by
  show (bindL (upto R) (fun x => (upto T).map (fun y => x :: y :: r))).length = R * T
  rw [len_bind_const _ T (fun x => by rw [AnimalArea.len_map2, len_upto]), len_upto]

theorem cntL_len {A : Type} (p : A → Bool) : ∀ l : List A, (∀ a, memL a l → p a = true) → cntL p l = l.length
  | [], _ => rfl
  | a :: l, h => by
    show (if p a = true then 1 else 0) + cntL p l = l.length + 1
    rw [h a (Or.inl rfl), cntL_len p l (fun b hb => h b (Or.inr hb)), Nat.add_comm]; rfl

theorem cnt_grid (R T : Nat) (r : List Nat) (x y : Nat) (hx : x + 1 ≤ R) (hy : y + 1 ≤ T) :
    cntL (fun w => lbeq (x :: y :: r) w) (grid R T r) = 1 := by
  show cntL _ (bindL (upto R) (fun x' => (upto T).map (fun y' => x' :: y' :: r))) = 1
  rw [cnt_bind]
  have inner : ∀ x', cntL (fun w => lbeq (x :: y :: r) w) ((upto T).map (fun y' => x' :: y' :: r)) = ib (x == x') := by
    intro x'
    rw [cntL_map]
    show cntL (fun y' => (x == x') && ((y == y') && lbeq r r)) (upto T) = ib (x == x')
    rw [lbeq_refl]
    cases hxx : (x == x')
    · exact cntL_false _ (fun _ => rfl) _
    · rw [FlatBd.cnt_line.cntL_ext_mem' (fun y' => true && ((y == y') && true)) (fun y' => y' == y) (upto T)
        (fun y' => by rw [FlatBd.lbeq_symm.beq_comm' y y']; cases (y' == y) <;> rfl), cnt_upto_eq y T hy]; rfl
  rw [sumL_ext_n _ _ inner]
  rw [sumL_ib_comm]
  exact cnt_upto_eq x R hx
where
  sumL_ext_n (f g : Nat → Nat) (h : ∀ a, f a = g a) : ∀ l, sumL f l = sumL g l
    | [] => rfl
    | a :: l => by show f a + sumL f l = g a + sumL g l; rw [h a, sumL_ext_n f g h l]
  sumL_ib_comm : ∀ l : List Nat, sumL (fun x' => ib (x == x')) l = cntL (fun x' => x' == x) l
    | [] => rfl
    | a :: l => by
      show ib (x == a) + sumL _ l = (if (a == x) = true then 1 else 0) + cntL _ l
      rw [sumL_ib_comm l, FlatBd.lbeq_symm.beq_comm' x a]; rfl

theorem swap_cnt (q : List Nat → List Nat → Bool) : ∀ (A B : List (List Nat)),
    sumV (fun v => cntL (fun u => q v u) B) A = sumV (fun u => cntL (fun v => q v u) A) B
  | [], B => (sumV_zero B).symm
  | a :: A, B => by
    show cntL (fun u => q a u) B + sumV _ A = sumV (fun u => (if q a u = true then 1 else 0) + cntL (fun v => q v u) A) B
    rw [swap_cnt q A B, sumV_add]
    congr 1
    exact (sumV_ib (fun u => q a u) B).symm

/-- **The flat surface has exactly RT plaquettes.** -/
theorem len_FV (n k R T : Nat) (r : List Nat) (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r) :
    (FV n k R T r).length = R * T := by
  have e1 : sumV (fun v => cntL (fun u => lbeq v u) (grid R T r)) (FV n k R T r) = (FV n k R T r).length := by
    rw [sumV_ext_mem _ (fun _ => 1) _ (fun v hv => by
      obtain ⟨x, y, e, hx, hy⟩ := isF_form R T r v (mem_filt_inv _ v _ hv).2
      rw [e]; exact cnt_grid R T r x y hx hy)]
    exact ones _
  have e2 : sumV (fun u => cntL (fun v => lbeq v u) (FV n k R T r)) (grid R T r) = (grid R T r).length := by
    rw [sumV_ext_mem _ (fun _ => 1) _ (fun u hu => by
      rw [cnt_FV n k R T r hR hT hr hrv u]
      obtain ⟨x, hx, hu'⟩ := mem_bindL_inv _ u _ hu
      obtain ⟨y, hy, e⟩ := mem_map_inv _ u _ hu'
      rw [← e]
      show ib (Nat.ble (x + 1) R && (Nat.ble (y + 1) T && lbeq r r)) = 1
      rw [ble_of_le _ _ (upto_lt R x hx), ble_of_le _ _ (upto_lt T y hy), lbeq_refl]; rfl)]
    exact ones _
  rw [← e1, swap_cnt, e2, len_grid]
where
  ones : ∀ l : List (List Nat), sumV (fun _ => 1) l = l.length
    | [] => rfl
    | _ :: l => by show 1 + sumV _ l = l.length + 1; rw [ones l, Nat.add_comm]

end FlatLen

#print axioms FlatLen.grid
#print axioms FlatLen.len_grid
#print axioms FlatLen.cntL_len
#print axioms FlatLen.cnt_grid
#print axioms FlatLen.swap_cnt
#print axioms FlatLen.len_FV

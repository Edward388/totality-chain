/-
  hodge/CauchyDet.lean — HODGE goal HC-T3c0 (Cauchy tools for complex numbers): the determinant gdet
  (stmt/hodgef/Proj, expansion along the first row) of a matrix of fixed shape whose entries are complex Cauchy
  numbers is Cauchy (approximation index n applied entrywise). This is the determinant factor of pullTerm in the
  Riemann sums of HC-T3.
    cauchy_congr     pointwise equal sequences: Cauchy moves across
    nth_ev, nth_cauchy, erase_ev, map_erase, mem_erase, mem_map_ex
    gdet_cons_map, gmul_nth, sign_cauchy, term_cauchy, det_step   one Laplace step
    cauchy_det       the statement
  Lean 4 core plus hodge/CauchyFold. Proofs by hand.
-/
import hodge.IteHand
import hodge.CauchyFold

namespace CauchyDet
open Open.HodgeF LibRat Open.RQ

theorem cauchy_congr (z w : CR) (h : ∀ n, z n = w n) (hz : CauchyC z) : CauchyC w := fun e he => by
  obtain ⟨N, hN⟩ := hz e he
  exact ⟨N, fun m n hm hn => by rw [← h m, ← h n]; exact hN m n hm hn⟩

theorem nth_ev : ∀ (r : List CR) (j n : Nat), nthD (r.map (fun f => f n)) j gzero = nthD r j zeroC n
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: r, j + 1, n => nth_ev r j n

theorem nth_cauchy : ∀ (r : List CR) (j : Nat), (∀ f, f ∈ r → CauchyC f) → CauchyC (nthD r j zeroC)
  | [], _, _ => P1OctPt.cauchy_cst gzero
  | f :: _, 0, h => h f (List.Mem.head _)
  | _ :: r, j + 1, h => nth_cauchy r j (fun f hf => h f (List.Mem.tail _ hf))

theorem erase_ev : ∀ (r : List CR) (j n : Nat), eraseAt (r.map (fun f => f n)) j = (eraseAt r j).map (fun f => f n)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | f :: r, j + 1, n => by
    show f n :: eraseAt (r.map (fun f => f n)) j = f n :: (eraseAt r j).map (fun f => f n)
    rw [erase_ev r j n]

theorem map_erase (j n : Nat) : ∀ rest : List (List CR),
    (rest.map (fun r => r.map (fun f => f n))).map (fun r => eraseAt r j)
      = (rest.map (fun r => eraseAt r j)).map (fun r => r.map (fun f => f n))
  | [] => rfl
  | r :: rest => by
    show eraseAt (r.map (fun f => f n)) j :: (rest.map (fun r => r.map (fun f => f n))).map (fun r => eraseAt r j)
      = (eraseAt r j).map (fun f => f n) :: (rest.map (fun r => eraseAt r j)).map (fun r => r.map (fun f => f n))
    rw [erase_ev r j n, map_erase j n rest]

theorem mem_erase {α : Type} {x : α} : ∀ (r : List α) (j : Nat), x ∈ eraseAt r j → x ∈ r
  | [], _, h => h
  | _ :: _, 0, h => List.Mem.tail _ h
  | a :: r, j + 1, h => by
    cases h with
    | head _ => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_erase r j h')

theorem mem_map_ex {α β : Type} (f : α → β) {y : β} : ∀ l : List α, y ∈ l.map f → ∃ x, x ∈ l ∧ y = f x
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head _ => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ h' =>
      obtain ⟨x, hx, e⟩ := mem_map_ex f l h'
      exact ⟨x, List.Mem.tail _ hx, e⟩

/-- One step of the Laplace expansion of gdet on an evaluated matrix, by definition. -/
theorem gdet_cons_map (k : Nat) (row : List CR) (rest : List (List CR)) (n : Nat) :
    gdet (k + 1) ((row :: rest).map (fun r => r.map (fun f => f n))) = (List.range (k + 1)).foldl (fun s j =>
      gadd s (if j % 2 = 0 then gmul (nthD (row.map (fun f => f n)) j gzero)
          (gdet k ((rest.map (fun r => r.map (fun f => f n))).map (fun r => eraseAt r j)))
        else gneg (gmul (nthD (row.map (fun f => f n)) j gzero)
          (gdet k ((rest.map (fun r => r.map (fun f => f n))).map (fun r => eraseAt r j)))))) gzero := rfl

/-- **An entry times a Cauchy number.** -/
theorem gmul_nth (row : List CR) (j : Nat) (w : CR) (hr : CauchyC (nthD row j zeroC)) (hw : CauchyC w) :
    CauchyC (fun n => gmul (nthD row j zeroC n) (w n)) :=
  CauchyOps.cauchy_gmul (nthD row j zeroC) w hr hw

/-- **A sign chosen by a decided condition keeps Cauchy numbers Cauchy.** -/
theorem sign_cauchy (c : Prop) [inst : Decidable c] (F : CR) (hF : CauchyC F) :
    CauchyC (fun n => @ite GQ c inst (F n) (gneg (F n))) := by
  cases inst with
  | isTrue _ => exact cauchy_congr F _ (fun _ => rfl) hF
  | isFalse _ => exact cauchy_congr (fun n => gneg (F n)) _ (fun _ => rfl) (CauchyOps.cauchy_gneg F hF)

set_option maxHeartbeats 1000000 in
/-- **One term of the Laplace expansion is Cauchy.** -/
theorem term_cauchy (k j : Nat)
    (ih : ∀ rows : List (List CR), (∀ r, r ∈ rows → ∀ f, f ∈ r → CauchyC f) →
      CauchyC (fun n => gdet k (rows.map (fun r => r.map (fun f => f n)))))
    (row : List CR) (rest : List (List CR)) (h : ∀ r, r ∈ row :: rest → ∀ f, f ∈ r → CauchyC f) :
    CauchyC (fun n => gmul (nthD (row.map (fun f => f n)) j gzero)
      (gdet k ((rest.map (fun r => r.map (fun f => f n))).map (fun r => eraseAt r j)))) := by
  have hrow : ∀ f, f ∈ row → CauchyC f := h row (List.Mem.head _)
  have hrest : ∀ r, r ∈ rest.map (fun r => eraseAt r j) → ∀ f, f ∈ r → CauchyC f := by
    intro r hr f hf
    obtain ⟨r0, hr0, e⟩ := mem_map_ex (fun r => eraseAt r j) rest hr
    rw [e] at hf
    exact h r0 (List.Mem.tail _ hr0) f (mem_erase r0 j hf)
  have hw := ih (rest.map (fun r => eraseAt r j)) hrest
  have ht0 := gmul_nth row j _ (nth_cauchy row j hrow) hw
  refine cauchy_congr _ _ (fun n => ?_) ht0
  show gmul (nthD row j zeroC n) (gdet k ((rest.map (fun r => eraseAt r j)).map (fun r => r.map (fun f => f n))))
    = gmul (nthD (row.map (fun f => f n)) j gzero) (gdet k ((rest.map (fun r => r.map (fun f => f n))).map (fun r => eraseAt r j)))
  rw [nth_ev row j n, map_erase j n rest]

set_option maxHeartbeats 1000000 in
/-- **One Laplace step: if every k x k determinant of Cauchy entries is Cauchy, so is a (k+1) x (k+1) one.** -/
theorem det_step (k : Nat)
    (ih : ∀ rows : List (List CR), (∀ r, r ∈ rows → ∀ f, f ∈ r → CauchyC f) →
      CauchyC (fun n => gdet k (rows.map (fun r => r.map (fun f => f n)))))
    (row : List CR) (rest : List (List CR)) (h : ∀ r, r ∈ row :: rest → ∀ f, f ∈ r → CauchyC f) :
    CauchyC (fun n => gdet (k + 1) ((row :: rest).map (fun r => r.map (fun f => f n)))) := by
  have hj : ∀ j, CauchyC (fun n => if j % 2 = 0 then gmul (nthD (row.map (fun f => f n)) j gzero)
          (gdet k ((rest.map (fun r => r.map (fun f => f n))).map (fun r => eraseAt r j)))
        else gneg (gmul (nthD (row.map (fun f => f n)) j gzero)
          (gdet k ((rest.map (fun r => r.map (fun f => f n))).map (fun r => eraseAt r j))))) := fun j =>
    sign_cauchy (j % 2 = 0) _ (term_cauchy k j ih row rest h)
  have hf := CauchyFold.cauchy_fold _ (List.range (k + 1)) (fun _ => gzero) (P1OctPt.cauchy_cst gzero) (fun j _ => hj j)
  refine cauchy_congr _ _ (fun n => ?_) hf
  show (List.range (k + 1)).foldl (fun s j =>
      gadd s (if j % 2 = 0 then gmul (nthD (row.map (fun f => f n)) j gzero)
          (gdet k ((rest.map (fun r => r.map (fun f => f n))).map (fun r => eraseAt r j)))
        else gneg (gmul (nthD (row.map (fun f => f n)) j gzero)
          (gdet k ((rest.map (fun r => r.map (fun f => f n))).map (fun r => eraseAt r j)))))) gzero
    = gdet (k + 1) ((row :: rest).map (fun r => r.map (fun f => f n)))
  exact (gdet_cons_map k row rest n).symm

/-- **The determinant of a matrix of Cauchy numbers is Cauchy.** -/
theorem cauchy_det : ∀ (k : Nat) (rows : List (List CR)), (∀ r, r ∈ rows → ∀ f, f ∈ r → CauchyC f) →
    CauchyC (fun n => gdet k (rows.map (fun r => r.map (fun f => f n))))
  | 0, _, _ => P1OctPt.cauchy_cst gone
  | _ + 1, [], _ => P1OctPt.cauchy_cst gone
  | k + 1, row :: rest, h => det_step k (cauchy_det k) row rest h

end CauchyDet
#print axioms CauchyDet.cauchy_congr
#print axioms CauchyDet.nth_ev
#print axioms CauchyDet.nth_cauchy
#print axioms CauchyDet.erase_ev
#print axioms CauchyDet.map_erase
#print axioms CauchyDet.mem_erase
#print axioms CauchyDet.mem_map_ex
#print axioms CauchyDet.gdet_cons_map
#print axioms CauchyDet.gmul_nth
#print axioms CauchyDet.sign_cauchy
#print axioms CauchyDet.term_cauchy
#print axioms CauchyDet.det_step
#print axioms CauchyDet.cauchy_det

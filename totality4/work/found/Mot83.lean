/-
  T333 piece Mot83. found/Mot83 -- projective elimination for several polynomials in one variable:
  over an algebraically closed field, for f /= 0 of length m + 2 and g_0, ..., g_k of length n + 1,
  the forms f, g_0, ..., g_k have a common zero in P^1 (a common root, or all top coefficients 0)
  iff Res_x(f, g_0 + t g_1 + ... + t^k g_k) = 0 for every t.

  The top coefficient of the combination is P(t) = sum t^j top(g_j) (coef_comb). Forward: Mot53
  res_root or Mot81 res_top. Backward: if top(f) /= 0, Mot77 multi_iff. If top(f) = 0 and P = 0,
  all top coefficients vanish. If top(f) = 0 and P /= 0, take the finite root list rs of f (Mot82);
  at every t either P(t) = 0 or some root a in rs has P_a(t) = 0 (Mot81 proj_iff), so the product
  of the polynomials P_a (Mot76 prodP) times P vanishes everywhere, is zero (Mot74), and since
  P /= 0 one factor P_a is zero (Mot73 domain, Mot76 extract).
    * allz; allz_t, allz_f, ev_map_zero, map_zero', coef_comb, proj_multi.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot82

namespace Found.Mot83

open DetChain (mul_zero zero_mul')
open Found.Mot1 (Fld)
open Found.Mot53 (evalU res res_root)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal mulR coef_add coef_scal)
open Found.Mot61 (ev_mul)
open Found.Mot70 (ne_of_beq)
open Found.Mot73 (domain)
open Found.Mot74 (poly_zero)
open Found.Mot76 (comb prodP ev_comb prod_zero_at extract map_zero)
open Found.Mot77 (comb_len comb_root multi_iff)
open Found.Mot81 (res_top proj_iff)
open Found.Mot82 (roots_fin)

section
variable {R : Type} (F : Fld R)

def allz : List R -> Bool
  | [] => true
  | c :: l => F.beq c F.zero && allz l

theorem allz_t : forall l : List R, allz F l = true -> Ext F.toCRing l []
  | [], _ => fun _ => rfl
  | c :: l, h => by
    cases e : F.beq c F.zero with
    | true =>
      have h' : allz F l = true := by
        have t : (F.beq c F.zero && allz F l) = true := h
        rw [e] at t
        exact t
      exact fun i => by
        cases i with
        | zero => exact F.beq_iff_l _ _ e
        | succ j => exact allz_t l h' j
    | false =>
      have t : (F.beq c F.zero && allz F l) = true := h
      rw [e] at t
      exact nomatch t

theorem allz_f : forall l : List R, allz F l = false -> Ext F.toCRing l [] -> False
  | [], h, _ => nomatch h
  | c :: l, h, E => by
    have hc : c = F.zero := E 0
    have t : (F.beq c F.zero && allz F l) = false := h
    rw [F.beq_iff_r _ _ hc] at t
    exact allz_f l t (fun i => E (i + 1))

theorem ev_map_zero (phi : List R -> R) (t : R) : forall gs : List (List R), (forall h, h ∈ gs -> phi h = F.zero) ->
    evalU F.toCRing t (gs.map phi) = F.zero
  | [], _ => rfl
  | g :: gs, H => by
    show F.add (phi g) (F.mul t (evalU F.toCRing t (gs.map phi))) = F.zero
    rw [H g (List.Mem.head _), ev_map_zero phi t gs (fun h hh => H h (List.Mem.tail _ hh)), mul_zero, F.zero_add]

theorem map_zero' (phi : List R -> R) : forall gs : List (List R), Ext F.toCRing (gs.map phi) [] ->
    forall g, g ∈ gs -> phi g = F.zero
  | [], _, _, hg => nomatch hg
  | g :: gs, h, g', hg => by
    cases hg with
    | head => exact h 0
    | tail _ h' => exact map_zero' phi gs (fun i => h (i + 1)) g' h'

theorem coef_comb (t : R) (n : Nat) : forall gs : List (List R),
    coef F.toCRing (comb F t gs) n = evalU F.toCRing t (gs.map (fun h => coef F.toCRing h n))
  | [] => rfl
  | g :: gs => by
    show coef F.toCRing (addR F.toCRing g (scal F.toCRing t (comb F t gs))) n =
      F.add (coef F.toCRing g n) (F.mul t (evalU F.toCRing t (gs.map (fun h => coef F.toCRing h n))))
    rw [coef_add, coef_scal, coef_comb t n gs]

/-- Projective elimination for several polynomials. -/
theorem proj_multi (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f : List R) (n m : Nat) (hf : f.length = m + 2) (hnz : Ext F.toCRing f [] -> False)
    (g : List R) (gs : List (List R)) (hg : g.length = n + 1) (hgs : forall h, h ∈ gs -> h.length = n + 1) :
    ((Exists fun a => evalU F.toCRing a f = F.zero /\ forall h, h ∈ g :: gs -> evalU F.toCRing a h = F.zero) \/
      (coef F.toCRing f (m + 1) = F.zero /\ forall h, h ∈ g :: gs -> coef F.toCRing h n = F.zero)) <->
      forall t, res F.toCRing f (comb F t (g :: gs)) n (n + (m + 1)) = F.zero := by
  refine ⟨fun h t => ?_, fun H => ?_⟩
  · cases h with
    | inl h1 =>
      have ⟨a, ha, hall⟩ := h1
      exact res_root F a f _ n m hf (comb_len F t n g gs hg hgs) ha (comb_root F a t _ hall)
    | inr h2 =>
      exact res_top F.toCRing f _ n m hf (comb_len F t n g gs hg hgs) h2.1
        (by rw [coef_comb]; exact ev_map_zero F _ t _ h2.2)
  · cases ef : F.beq (coef F.toCRing f (m + 1)) F.zero with
    | false => exact Or.inl ((multi_iff F closed f n m hf (ne_of_beq F _ ef) g gs hg hgs).mpr H)
    | true =>
      have tf := F.beq_iff_l _ _ ef
      cases ep : allz F ((g :: gs).map (fun h => coef F.toCRing h n)) with
      | true => exact Or.inr ⟨tf, map_zero' F _ _ (allz_t F _ ep)⟩
      | false =>
        have ⟨rs, hrs⟩ := roots_fin F closed (m + 1) f hf hnz
        have hz := poly_zero F closed
          (mulR F.toCRing (prodP F f (g :: gs) rs) ((g :: gs).map (fun h => coef F.toCRing h n))) (fun t => by
            rw [ev_mul]
            cases (proj_iff F closed f _ n m hf (comb_len F t n g gs hg hgs)).mp (H t) with
            | inl h1 =>
              have ⟨a, ha1, ha2⟩ := h1
              rw [ev_comb] at ha2
              rw [prod_zero_at F f (g :: gs) t a ha1 ha2 rs (hrs a ha1), zero_mul']
            | inr h2 =>
              have e := h2.2
              rw [coef_comb] at e
              rw [e, mul_zero])
        cases domain F _ _ _ (Nat.le_refl _) hz with
        | inl h1 =>
          have ⟨a, ha, hm⟩ := extract F f (g :: gs) rs h1
          exact Or.inl ⟨a, ha, map_zero F a _ hm⟩
        | inr h2 => exact False.elim (allz_f F _ ep h2)

end

end Found.Mot83

#print axioms Found.Mot83.allz_t
#print axioms Found.Mot83.allz_f
#print axioms Found.Mot83.ev_map_zero
#print axioms Found.Mot83.map_zero'
#print axioms Found.Mot83.coef_comb
#print axioms Found.Mot83.proj_multi

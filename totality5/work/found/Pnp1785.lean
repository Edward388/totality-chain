/-
  T330 piece 1785. found/Pnp1785 -- moving a goal cell from the checker J to the certificate J
  (route (a)-2, PNP_MAP note 91 progress 436, completeness step H9b2): the checker treats node 0 as in
  J (Pnp1783) and reads its table value g 0; the certificate takes node 0 outside J (jOff, Pnp1777)
  and reads it from the witness list, where consistency forces the block-0 value F 0 []. For a block
  function F whose value at a block j + 1 depends on the predecessor values only up to a reflexive
  read relation Rv (as F2 does, Pnp1784), with Rv (g 0) (F 0 []) and node 0 without predecessors:
  a consistent covering list w of the certificate set, with its node-0 entries removed (rm0), is a
  consistent covering list of the checker set (cons_rm0, covw_rm0), and the goal cell Qc of the
  checker set through it gives the goal cell of the certificate set through w (qc_move).

  rm0, lk_rm0, covw_rm0, cons_rm0, qc_move.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1779
import found.Pnp1781
import found.Pnp1285

namespace Found.Pnp1785

set_option autoImplicit false

open Found.Pnp690 (look look_congr)
open Found.Pnp752 (V2)
open Found.Pnp1279 (lk vw Cons CovW lk_mem)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1777 (jOff)

/-- The list without its node-0 entries. -/
def rm0 {α : Type} : List (Prod Nat α) -> List (Prod Nat α)
  | [] => []
  | e :: w => match e.1 with
    | 0 => rm0 w
    | _ + 1 => e :: rm0 w

theorem lk_rm0 {α : Type} (u : Nat) (hu : 0 < u) : forall (w : List (Prod Nat α)), lk (rm0 w) u = lk w u
  | [] => rfl
  | e :: w => by
    cases e with
    | mk x a =>
      cases x with
      | zero =>
        show lk (rm0 w) u = (match Nat.beq 0 u with | true => some a | false => lk w u)
        cases u with
        | zero => exact absurd hu (Nat.lt_irrefl 0)
        | succ u => exact lk_rm0 (u + 1) hu w
      | succ x =>
        show (match Nat.beq (x + 1) u with | true => some a | false => lk (rm0 w) u) =
          (match Nat.beq (x + 1) u with | true => some a | false => lk w u)
        rw [lk_rm0 u hu w]

theorem mem_rm0 {α : Type} (e : Prod Nat α) : forall (w : List (Prod Nat α)), e ∈ rm0 w -> e ∈ w /\ 0 < e.1
  | [], h => by cases h
  | f :: w, h => by
    cases f with
    | mk x a =>
      cases x with
      | zero =>
        have h' : e ∈ rm0 w := h
        obtain ⟨m, p⟩ := mem_rm0 e w h'
        exact ⟨List.Mem.tail _ m, p⟩
      | succ x =>
        have h' : e ∈ (x + 1, a) :: rm0 w := h
        cases h' with
        | head => exact ⟨List.Mem.head _, Nat.succ_pos x⟩
        | tail _ h'' =>
          obtain ⟨m, p⟩ := mem_rm0 e w h''
          exact ⟨List.Mem.tail _ m, p⟩

section
variable (d : V2) (pr : Nat -> List Nat) (hp0 : pr 0 = [])
  (F : Nat -> List V2 -> V2) (J : Nat -> Bool) (hJ0 : J 0 = true) (g : Nat -> V2)
  (Rv : V2 -> V2 -> Prop) (hR : forall a, Rv a a) (hR0 : Rv (g 0) (F 0 []))
  (hF : forall j (f f' : Nat -> V2) (is : List Nat), (forall i, i ∈ is -> Rv (f i) (f' i)) ->
    F (j + 1) (look f is) = F (j + 1) (look f' is))

include hJ0 in
theorem covw_rm0 (w : List (Prod Nat V2)) (i : Nat) (h : CovW pr (jOff J) w i) : CovW pr J (rm0 w) i := by
  intro u hu hJu
  cases u with
  | zero => rw [hJ0] at hJu; exact Bool.noConfusion hJu
  | succ u =>
    obtain ⟨a, ha⟩ := h (u + 1) hu hJu
    exact ⟨a, (lk_rm0 (u + 1) (Nat.succ_pos u) w).trans ha⟩

include hp0 hJ0 hR hR0 in
/-- The values read through w for the certificate set and through rm0 w for the checker set are
    related at every predecessor of a covered node. -/
theorem vw_rel (w : List (Prod Nat V2)) (hc : Cons d pr F (jOff J) g w) (i : Nat)
    (hcov : CovW pr (jOff J) w i) :
    forall u, u ∈ pr i -> Rv (vw d J g (rm0 w) u) (vw d (jOff J) g w u) := by
  intro u hu
  cases u with
  | zero =>
    obtain ⟨a, ha⟩ := hcov 0 hu rfl
    have hm := lk_mem w 0 a ha
    obtain ⟨_, _, hv⟩ := hc (0, a) hm
    have e1 : vw d J g (rm0 w) 0 = g 0 := by
      show (match J 0 with | true => g 0 | false => _) = g 0
      rw [hJ0]
    have e2 : vw d (jOff J) g w 0 = F 0 [] := by
      unfold vw
      rw [show jOff J 0 = false from rfl, ha]
      show a = F 0 []
      have hv' : a = F 0 (look (vw d (jOff J) g w) (pr 0)) := hv
      rw [hv', hp0]
      rfl
    rw [e1, e2]
    exact hR0
  | succ u =>
    have e : vw d J g (rm0 w) (u + 1) = vw d (jOff J) g w (u + 1) := by
      unfold vw
      rw [show jOff J (u + 1) = J (u + 1) from rfl, lk_rm0 (u + 1) (Nat.succ_pos u) w]
    rw [e]
    exact hR _

include hp0 hJ0 hR hR0 hF in
theorem cons_rm0 (w : List (Prod Nat V2)) (hc : Cons d pr F (jOff J) g w) : Cons d pr F J g (rm0 w) := by
  intro e he
  obtain ⟨hm, hpos⟩ := mem_rm0 e w he
  obtain ⟨h1, h2, h3⟩ := hc e hm
  cases e with
  | mk x a =>
    cases x with
    | zero => exact absurd hpos (Nat.lt_irrefl 0)
    | succ x =>
      refine ⟨h1, covw_rm0 pr J hJ0 w (x + 1) h2, ?_⟩
      show a = F (x + 1) (look (vw d J g (rm0 w)) (pr (x + 1)))
      rw [show a = F (x + 1) (look (vw d (jOff J) g w) (pr (x + 1))) from h3]
      exact (hF x _ _ (pr (x + 1)) (vw_rel d pr hp0 F J hJ0 g Rv hR hR0 w hc (x + 1) h2)).symm

include hp0 hJ0 hR hR0 hF in
theorem qc_move (H : Nat -> List (Prod Nat Nat)) (Acc : V2 -> Bool) (N j : Nat)
    (w : List (Prod Nat V2)) (hc : Cons d pr F (jOff J) g w) (hcov : CovW pr (jOff J) w (j + 1))
    (hq : Qc F J g H Acc N (j + 1) (valW d pr F J g (rm0 w) (j + 1)) (look (vw d J g (rm0 w)) (pr (j + 1)))) :
    Qc F (jOff J) g H Acc N (j + 1) (valW d pr F (jOff J) g w (j + 1)) (look (vw d (jOff J) g w) (pr (j + 1))) := by
  have hl := hF j _ _ (pr (j + 1)) (vw_rel d pr hp0 F J hJ0 g Rv hR hR0 w hc (j + 1) hcov)
  have hv : valW d pr F J g (rm0 w) (j + 1) = valW d pr F (jOff J) g w (j + 1) := by
    show (match J (j + 1) with | true => g (j + 1) | false => F (j + 1) (look (vw d J g (rm0 w)) (pr (j + 1)))) =
      (match J (j + 1) with | true => g (j + 1) | false => F (j + 1) (look (vw d (jOff J) g w) (pr (j + 1))))
    rw [hl]
  obtain ⟨q1, q2, q3⟩ := hq
  rw [hv] at q2 q3
  exact ⟨fun h => (q1 h).trans hl, q2, q3⟩

end

end Found.Pnp1785

#print axioms Found.Pnp1785.lk_rm0
#print axioms Found.Pnp1785.mem_rm0
#print axioms Found.Pnp1785.covw_rm0
#print axioms Found.Pnp1785.vw_rel
#print axioms Found.Pnp1785.cons_rm0
#print axioms Found.Pnp1785.qc_move

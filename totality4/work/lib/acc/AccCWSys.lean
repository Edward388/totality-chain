/-
  lib/acc/AccCWSys.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 202 (wall W34a, the
  Tardos–Barrington route, step B): Chevalley–Warning for systems on the Boolean cube modulo 2. Cube degree passes
  to sublists (CD_sub) and to shifted functions Y ↦ f (W ++ Y) (CD_shift); a function of cube degree below |U|
  has an even sum over all subsets of U (cd_even); hence finitely many functions h of cube degree d modulo 2,
  all even at the empty set, have a common nonempty even point Y ⊆ R as soon as (number of h)·d < |R| (cz: the
  product Π (1 + h) is odd at the empty set and has degree below |R|).
    pw_subl, subl_pw, CD_sub, CD_shift, pw_split, cd_even, pwt, pw_eq, pwt_ne, pwt_pw, prodZ, CD_prodZ, prodZ_nil,
    odd_mem, prodZ_odd, cz
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCubeProj

namespace LibAccCWSys
open LibMod LibAccSubs LibAccDegDSym LibAccCube2 LibAccCubeAlt LibAccCubeDeg LibAccCubeProj

theorem pw_subl : ∀ (U Y : List Nat), Y ∈ pw U → SubL Y U
  | [], Y, h => match Y, h with
    | [], _ => trivial
    | _ :: _, h => nomatch h
  | x :: U, Y, h =>
    match mem_app_or Y _ _ h with
    | Or.inl h1 => subl_cons x Y U (pw_subl U Y h1)
    | Or.inr h2 => by
      obtain ⟨T, e, hT⟩ := mem_map_cons x Y _ h2
      rw [e]; exact Or.inl ⟨rfl, pw_subl U T hT⟩

theorem subl_pw : ∀ (U Y : List Nat), SubL Y U → Y ∈ pw U
  | [], Y, h => match Y, h with
    | [], _ => List.Mem.head _
  | x :: U, [], _ => pw_l (subl_pw U [] (sn U))
  | x :: U, t :: T, h => by
    match h with
    | Or.inl ⟨e, h1⟩ => rw [e]; exact pw_r (subl_pw U T h1)
    | Or.inr h2 => exact pw_l (subl_pw U (t :: T) h2)

/-- **Cube degree passes to sublists.** -/
theorem CD_sub {m : Nat} : ∀ (U U' : List Nat) (d : Nat) (f : List Nat → Nat), SubL U' U → CD m U d f → CD m U' d f
  | [], U', _, _, hs, _ => match U', hs with
    | [], _ => trivial
  | x :: U, [], _, _, _, _ => trivial
  | x :: U, t :: T, 0, f, hs, h => by
    match hs with
    | Or.inl ⟨e, hT⟩ =>
      rw [e]
      exact ⟨CD_sub U T 0 f hT h.1, fun Y hY => h.2 Y (subl_pw U Y (subl_trans Y T U (pw_subl T Y hY) hT))⟩
    | Or.inr h2 => exact CD_sub U (t :: T) 0 f h2 h.1
  | x :: U, t :: T, d + 1, f, hs, h => by
    match hs with
    | Or.inl ⟨e, hT⟩ =>
      rw [e]
      obtain ⟨h1, g, hg, h2⟩ := h
      exact ⟨CD_sub U T (d + 1) f hT h1, g, CD_sub U T d g hT hg,
        fun Y hY => h2 Y (subl_pw U Y (subl_trans Y T U (pw_subl T Y hY) hT))⟩
    | Or.inr h2 => exact CD_sub U (t :: T) (d + 1) f h2 h.1

/-- **Shifting by a disjoint prefix keeps the cube degree.** -/
theorem CD_shift {m : Nat} (hm : 0 < m) (W R : List Nat) : ∀ (d : Nat) (f : List Nat → Nat),
    CD m (W ++ R) d f → CD m R d (fun Y => f (W ++ Y))
  | 0, f, h => CD_congr hm R 0 f _ (fun Y hY => (blk0 W R f h Y hY).symm) (CD_drop W R 0 f h)
  | d + 1, f, h => by
    obtain ⟨g, hg, eg⟩ := blk_diff hm W R d f h
    exact CD_congr hm R (d + 1) (fun Y => f Y + g Y) _ (fun Y hY => (eg Y hY).symm)
      (CD_add hm R (d + 1) f g (CD_drop W R (d + 1) f h) (CD_mono hm R d g hg))

theorem pw_split : ∀ (U : List Nat) (f : List Nat → Nat), sumLL f (pw U) = sumLL f (pw2 U).1 + sumLL f (pw2 U).2
  | [], f => rfl
  | x :: U, f => by
    show sumLL f (pw U ++ (pw U).map (List.cons x))
      = sumLL f ((pw2 U).1 ++ (pw2 U).2.map (List.cons x)) + sumLL f ((pw2 U).2 ++ (pw2 U).1.map (List.cons x))
    rw [sumL_app, sumL_map, sumL_app, sumL_map, sumL_app, sumL_map, pw_split U f, pw_split U (fun T => f (x :: T))]
    generalize sumLL f (pw2 U).1 = p; generalize sumLL f (pw2 U).2 = q
    generalize sumLL (fun T => f (x :: T)) (pw2 U).1 = r; generalize sumLL (fun T => f (x :: T)) (pw2 U).2 = s
    lib_nat

/-- **Cube sums of low cube degree are even.** -/
theorem cd_even (U : List Nat) (d : Nat) (f : List Nat → Nat) (h : CD 2 U d f) (hl : d < U.length) :
    md 2 (sumLL f (pw U)) = 0 := by
  have h2 : 0 < 2 := by decide
  rw [pw_split, md_add h2, cd_alt h2 U d f h hl]
  have hr := md_lt h2 (sumLL f (pw2 U).2)
  generalize md 2 (sumLL f (pw2 U).2) = r at hr ⊢
  match r, hr with
  | 0, _ => rfl
  | 1, _ => rfl
  | r + 2, hr => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr)) (Nat.not_succ_le_zero r)

/-- the nonempty subsets. -/
def pwt : List Nat → List (List Nat)
  | [] => []
  | x :: U => pwt U ++ (pw U).map (List.cons x)

theorem pw_eq : ∀ U : List Nat, pw U = [] :: pwt U
  | [] => rfl
  | x :: U => by
    show pw U ++ (pw U).map (List.cons x) = [] :: (pwt U ++ (pw U).map (List.cons x))
    rw [pw_eq U]; rfl

theorem pwt_ne : ∀ (U Y : List Nat), Y ∈ pwt U → Y ≠ []
  | [], _, h => nomatch h
  | x :: U, Y, h =>
    match mem_app_or Y _ _ h with
    | Or.inl h1 => pwt_ne U Y h1
    | Or.inr h2 => by
      obtain ⟨T, e, _⟩ := mem_map_cons x Y _ h2
      rw [e]; exact fun c => nomatch c

theorem pwt_pw (U Y : List Nat) (h : Y ∈ pwt U) : Y ∈ pw U := by
  rw [pw_eq]; exact List.Mem.tail _ h

/-- Π_{h} (1 + h Y). -/
def prodZ : List (List Nat → Nat) → List Nat → Nat
  | [], _ => 1
  | h :: hs, Y => (1 + h Y) * prodZ hs Y

theorem CD_prodZ (R : List Nat) (d : Nat) : ∀ hs : List (List Nat → Nat), (∀ h, h ∈ hs → CD 2 R d h) →
    CD 2 R (hs.length * d) (prodZ hs)
  | [], _ => CD_const 2 1 R _
  | h :: hs, H => by
    have t := CD_mul (by decide : 0 < 2) R d (hs.length * d) (fun Y => 1 + h Y) (prodZ hs)
      (CD_add (by decide : 0 < 2) R d _ _ (CD_const 2 1 R d) (H h (List.Mem.head _)))
      (CD_prodZ R d hs (fun h' hh' => H h' (List.Mem.tail _ hh')))
    have e : d + hs.length * d = (hs.length + 1) * d := by
      rw [Nat.succ_mul]; exact Nat.add_comm _ _
    exact e ▸ t

theorem prodZ_nil : ∀ hs : List (List Nat → Nat), (∀ h, h ∈ hs → md 2 (h []) = 0) → md 2 (prodZ hs []) = 1
  | [], _ => rfl
  | h :: hs, H => by
    show md 2 ((1 + h []) * prodZ hs []) = 1
    rw [md_mul (by decide : 0 < 2), prodZ_nil hs (fun h' hh' => H h' (List.Mem.tail _ hh')), ← md_add_r (by decide : 0 < 2),
      H h (List.Mem.head _)]
    rfl

theorem odd_mem (Z : List Nat → Nat) : ∀ L : List (List Nat), md 2 (sumLL Z L) ≠ 0 → ∃ Y, Y ∈ L ∧ md 2 (Z Y) ≠ 0
  | [], h => absurd rfl h
  | T :: L, h => by
    match e : md 2 (Z T) with
    | 0 =>
      have h' : md 2 (sumLL Z L) ≠ 0 := by
        intro z; apply h
        show md 2 (Z T + sumLL Z L) = 0
        rw [md_add (by decide : 0 < 2), e, z]; rfl
      obtain ⟨Y, hY, hz⟩ := odd_mem Z L h'
      exact ⟨Y, List.Mem.tail _ hY, hz⟩
    | k + 1 => exact ⟨T, List.Mem.head _, fun c => Nat.noConfusion (e.symm.trans c)⟩

theorem prodZ_odd (Y : List Nat) : ∀ hs : List (List Nat → Nat), md 2 (prodZ hs Y) ≠ 0 → ∀ h, h ∈ hs → md 2 (h Y) = 0
  | [], _, _, hh => nomatch hh
  | h :: hs, H, h', hh' => by
    have h2 : 0 < 2 := by decide
    have H' : md 2 (md 2 (1 + h Y) * md 2 (prodZ hs Y)) ≠ 0 := by
      intro z; apply H; show md 2 ((1 + h Y) * prodZ hs Y) = 0; rw [md_mul h2]; exact z
    have ha : md 2 (1 + h Y) ≠ 0 := fun z => H' (by rw [z, Nat.zero_mul]; rfl)
    have hb : md 2 (prodZ hs Y) ≠ 0 := fun z => H' (by rw [z, Nat.mul_zero]; rfl)
    match hh' with
    | List.Mem.head _ =>
      rw [← md_add_r h2] at ha
      have hr := md_lt h2 (h' Y)
      generalize md 2 (h' Y) = r at ha hr ⊢
      match r, hr with
      | 0, _ => rfl
      | 1, _ => exact absurd (rfl : md 2 (1 + 1) = 0) ha
      | r + 2, hr => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hr)) (Nat.not_succ_le_zero r)
    | List.Mem.tail _ hm => exact prodZ_odd Y hs hb h' hm

/-- **Common nonempty zero modulo 2 (Chevalley–Warning for systems).** -/
theorem cz (R : List Nat) (d : Nat) (hs : List (List Nat → Nat)) (hcd : ∀ h, h ∈ hs → CD 2 R d h)
    (h0 : ∀ h, h ∈ hs → md 2 (h []) = 0) (hlen : hs.length * d < R.length) :
    ∃ Y, Y ∈ pw R ∧ Y ≠ [] ∧ ∀ h, h ∈ hs → md 2 (h Y) = 0 := by
  have h2 : 0 < 2 := by decide
  have ev := cd_even R _ (prodZ hs) (CD_prodZ R d hs hcd) hlen
  rw [pw_eq] at ev
  have ev' : md 2 (1 + sumLL (prodZ hs) (pwt R)) = 0 := by
    have t : md 2 (prodZ hs [] + sumLL (prodZ hs) (pwt R)) = 0 := ev
    rw [md_add h2, prodZ_nil hs h0] at t
    rw [md_add h2]
    exact t
  have odd : md 2 (sumLL (prodZ hs) (pwt R)) ≠ 0 := by
    intro z
    rw [md_add h2, z] at ev'
    exact Nat.noConfusion ev'
  obtain ⟨Y, hY, hz⟩ := odd_mem (prodZ hs) (pwt R) odd
  exact ⟨Y, pwt_pw R Y hY, pwt_ne R Y hY, prodZ_odd Y hs hz⟩

end LibAccCWSys

#print axioms LibAccCWSys.pw_subl
#print axioms LibAccCWSys.subl_pw
#print axioms LibAccCWSys.CD_sub
#print axioms LibAccCWSys.CD_shift
#print axioms LibAccCWSys.pw_split
#print axioms LibAccCWSys.cd_even
#print axioms LibAccCWSys.pw_eq
#print axioms LibAccCWSys.pwt_ne
#print axioms LibAccCWSys.pwt_pw
#print axioms LibAccCWSys.CD_prodZ
#print axioms LibAccCWSys.prodZ_nil
#print axioms LibAccCWSys.odd_mem
#print axioms LibAccCWSys.prodZ_odd
#print axioms LibAccCWSys.cz

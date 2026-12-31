/-
  T165 (general), part G6c. found/IZ20 — idealization in the internal
  ultrapower inside a model of ZFC (I = finite members of Y, U fine):
  * a finite set z₀ of Y: a function almost everywhere in z₀ is almost
    everywhere one of its members (Kuratowski induction);
  * (→) for every i ∈ I, Łoś at constants puts a witness for the finite set
    i into Y; a function choosing them works for every standard y, since
    {i | y ∈ i} ∈ U;
  * (←) elements of a standard finite set are standard.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IZ19
import found.Ist4

namespace Found

namespace IZ

open FO FOCT NBGc RF AK

variable {M : ZM} (P : UP M)

/-! ## fixing standard parameters -/

theorem cparams (K : CP.Classical') {k : Nat} (fs : Nat → M.D) (hfs : ∀ n, FnY M P.I P.Y (fs n))
    (hg : ∀ i, i < k → STU M P.U P.Y (fs i)) :
    ∃ yv cs : Nat → M.D, (∀ n, In M (yv n) P.Y) ∧ (∀ n, IsC P (cs n) (yv n)) ∧
      (∀ n, Sim M P.U (fs n) (mixk M k cs fs n)) ∧ (∀ n, FnY M P.I P.Y (mixk M k cs fs n)) :=
  let Pn : Nat → M.D → Prop := fun n y => In M y P.Y ∧ (n < k → AEU M P.U (fun i => ∀ a, InG M (fs n) i a → Ceq M.R a y))
  have exn : ∀ n, ∃ y, Pn n y := fun n => (Nat.lt_or_ge n k).elim
    (fun h => match hg n h with
      | ⟨y, hy, hA⟩ => ⟨y, hy, fun _ => hA⟩)
    (fun h => match P.hY with
      | ⟨y, hy⟩ => ⟨y, hy, fun h' => absurd h' (Nat.not_lt_of_le h)⟩)
  let yv : Nat → M.D := fun n => K.ch (Pn n) (exn n)
  have hyv : ∀ n, Pn n (yv n) := fun n => K.ch_spec (Pn n) (exn n)
  let cs : Nat → M.D := fun n => K.ch (fun c => IsC P c (yv n)) (isC_ex P (hyv n).1)
  have hcs : ∀ n, IsC P (cs n) (yv n) := fun n => K.ch_spec (fun c => IsC P c (yv n)) (isC_ex P (hyv n).1)
  ⟨yv, cs, fun n => (hyv n).1, hcs,
   fun n => (Nat.lt_or_ge n k).elim
    (fun h => by
      show Sim M P.U (fs n) (mixk M k cs fs n)
      rw [mixk_lt M k cs fs h]
      exact sim_C P (hcs n) ((hyv n).2 h))
    (fun h => by
      show Sim M P.U (fs n) (mixk M k cs fs n)
      rw [mixk_ge M k cs fs h]
      exact sim_refl M P.hIU (hfs n)),
   fun n => (Nat.lt_or_ge n k).elim
    (fun h => by show FnY M P.I P.Y (mixk M k cs fs n); rw [mixk_lt M k cs fs h]; exact (hcs n).1)
    (fun h => by show FnY M P.I P.Y (mixk M k cs fs n); rw [mixk_ge M k cs fs h]; exact hfs n)⟩

theorem E1 {k : Nat} {fs cs : Nat → M.D} (hfs : ∀ n, FnY M P.I P.Y (fs n))
    (sw : ∀ n, Sim M P.U (fs n) (mixk M k cs fs n)) (hws : ∀ n, FnY M P.I P.Y (mixk M k cs fs n))
    {φ : Fm} (hf : FV (k + 1) φ) {d : M.D} (hd : FnY M P.I P.Y d) : SS P φ (ext fs d) ↔ SS P φ (ext cs d) :=
  have agr : ∀ n, n < k + 1 → ext (mixk M k cs fs) d n = ext cs d n := fun n hn => match n with
    | 0 => rfl
    | _ + 1 => mixk_lt M k cs fs (Nat.lt_of_succ_lt_succ hn)
  (ss_resp P (fnY_ext P hfs hd) (fnY_ext P hws hd) (sim_ext P sw hd)).trans
    ⟨satG_agree _ _ φ (k + 1) hf agr, satG_agree _ _ φ (k + 1) hf (fun n hn => (agr n hn).symm)⟩

theorem E2 {k : Nat} {fs cs : Nat → M.D} (hfs : ∀ n, FnY M P.I P.Y (fs n))
    (sw : ∀ n, Sim M P.U (fs n) (mixk M k cs fs n)) (hws : ∀ n, FnY M P.I P.Y (mixk M k cs fs n))
    {φ : Fm} (hf : FV (k + 2) φ) {d e : M.D} (hd : FnY M P.I P.Y d) (he : FnY M P.I P.Y e) :
    SS P φ (ext (ext fs d) e) ↔ SS P φ (ext (ext cs d) e) :=
  have agr : ∀ n, n < k + 2 → ext (ext (mixk M k cs fs) d) e n = ext (ext cs d) e n := fun n hn => match n with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => mixk_lt M k cs fs (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn))
  (ss_resp P (fnY_ext P (fnY_ext P hfs hd) he) (fnY_ext P (fnY_ext P hws hd) he) (sim_ext P (sim_ext P sw hd) he)).trans
    ⟨satG_agree _ _ φ (k + 2) hf agr, satG_agree _ _ φ (k + 2) hf (fun n hn => (agr n hn).symm)⟩

/-! ## finite standard sets -/

theorem fin_ae (K : CP.Classical') {z0 : M.D} (hz : FinD M z0) {y : M.D} (hy : FnY M P.I P.Y y)
    (h : AEU M P.U (fun i => ∀ a, InG M y i a → In M a z0)) :
    ∃ y0, In M y0 z0 ∧ AEU M P.U (fun i => ∀ a, InG M y i a → Ceq M.R a y0) :=
  kur_ind M (P := fun u => AEU M (u 1) (fun i => ∀ a, InG M (u 2) i a → In M a (u 0)) →
      ∃ y0, In M y0 (u 0) ∧ AEU M (u 1) (fun i => ∀ a, InG M (u 2) i a → Ceq M.R a y0))
    (def_imp M (def_AEUx M (def_all M (def_imp M (def_InG M 5 1 0) (def_mem M 0 3))) 1)
      (def_ex M (def_and M (def_mem M 0 1) (def_AEUx M (def_all M (def_imp M (def_InG M 6 1 0) (def_ceq M 0 3))) 2))))
    (fun n => match n with
      | 0 => P.U
      | _ + 1 => y) hz
    (fun _ he h' => (aeu_false M P.hU h' (fun i hi p => match hy.1 i hi with
      | ⟨a, _, ha⟩ => he a (p a ha))).elim)
    (fun u t _ _ _ ih hu' h' => match sep M (def_all M (def_imp M (def_InG M 2 1 0) (def_mem M 0 3)))
        (fun n => match n with
          | 0 => y
          | _ + 1 => u) P.I with
      | ⟨S, hS⟩ => (K.lem (AEU M P.U (fun i => ∀ a, InG M y i a → In M a u))).elim
        (fun hin => match ih hin with
          | ⟨y0, hy0, hA⟩ => ⟨y0, (hu' y0).2 (.inl hy0), hA⟩)
        (fun hnin => match sep M (def_not M (def_mem M 0 1)) (fun _ => S) P.I with
          | ⟨C, hC⟩ => (P.hult S C (fun t ht => ((hS t).1 ht).1) hC).elim
            (fun hSU => (hnin ⟨S, hSU, fun _ hi => ((hS _).1 hi).2⟩).elim)
            (fun hCU => ⟨t, (hu' t).2 (.inr (ceq_refl M.R t)), aeu_mono M P.hU (aeu_and M P.hU h' ⟨C, hCU, fun _ hi => hi⟩)
              (fun i hiI ⟨p, hiC⟩ a ha => ((hu' a).1 (p a ha)).elim
                (fun hau => (((hC i).1 hiC).2 ((hS i).2 ⟨hiI, fun a' ha' =>
                  mem_ceq_l M (hy.2 i a a' hiI ha ha') hau⟩)).elim)
                id)⟩)))
    h

/-! ## idealization -/

theorem eBG {D : Type} (R : Nat → List D → Prop) (C : D → Prop) (B : Fm) (w : Nat → D) (z x y : D) :
    SatG R C (ren (up (up Nat.succ)) B) (ext (ext (ext w z) x) y) ↔ SatG R C B (ext (ext w x) y) :=
  (satG_ren R C B _ _).trans (satG_ext R C B (fun n => match n with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl))

def σd (b k : Nat) : Nat → Nat
  | 0 => 0
  | 1 => b + 1
  | n + 2 => n + 1 + k + 1

def Pid (B : Fm) (τ : Nat → M.D) (i a : M.D) : Prop :=
  ∀ y0, In M y0 (τ 0) → In M y0 i → SatG M.R (YC M (τ 0)) B (ext (ext (fun n => τ (n + 1)) a) y0)

theorem def_Pid (B : Fm) (hl : L0 B) (a b k : Nat) : Def M (fun u => Pid B (fun n => u (n + k)) (u a) (u b)) :=
  have hX : Def M (fun u => SatG M.R (YC M (u (0 + k + 1))) B (ext (ext (fun n => u (n + 1 + k + 1)) (u (b + 1))) (u 0))) :=
    def_congr M (fun u => satG_ext _ _ B (v := fun n => u (σd b k n))
        (w := ext (ext (fun n => u (n + 1 + k + 1)) (u (b + 1))) (u 0)) (fun n => match n with
          | 0 => rfl
          | 1 => rfl
          | _ + 2 => rfl))
      (def_SatY M B hl (0 + k + 1) (σd b k))
  def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_mem M 0 (0 + k + 1)) (def_imp M (def_mem M 0 (a + 1)) hX)))

theorem finF_S (K : CP.Classical') (hac : ACsem M)
    (hRF : ∀ v : Nat → M.D, (∀ n, In M (v n) P.Y) → (SatG M.R (YC M P.Y) IST.FinF v ↔ Sat M.R IST.FinF v))
    (fs : Nat → M.D) (hfs : ∀ n, FnY M P.I P.Y (fs n)) {z c z0 : M.D} (hz : FnY M P.I P.Y z) (hc : IsC P c z0)
    (hz0 : In M z0 P.Y) (sz : Sim M P.U z c) : SS P IST.FinF (ext fs z) ↔ FinD M z0 :=
  have hf1 : FV 1 IST.FinF := fvB_ok 1 IST.FinF rfl
  have agr : ∀ n, n < 1 → ext fs c n = (fun _ => c) n := fun n hn => match n with
    | 0 => rfl
    | _ + 1 => absurd (Nat.lt_of_succ_lt_succ hn) (Nat.not_lt_zero _)
  Iff.trans (ss_resp P (fnY_ext P hfs hz) (fnY_ext P hfs hc.1) (fun n => match n with
      | 0 => sz
      | n + 1 => sim_refl M P.hIU (hfs n)))
    (Iff.trans ⟨satG_agree _ _ IST.FinF 1 hf1 agr, satG_agree _ _ IST.FinF 1 hf1 (fun n hn => (agr n hn).symm)⟩
      (Iff.trans (losC M P.hU P.hIU K hac P.hult P.hY IST.FinF IST.l0_FinF (fun _ => c) (fun _ => z0) (fun _ => hc.1)
        (fun _ i hi => hc.2 i hi)) (hRF (fun _ => z0) (fun _ => hz0))))

theorem ideal_S (K : CP.Classical') (hac : ACsem M)
    (hRF : ∀ v : Nat → M.D, (∀ n, In M (v n) P.Y) → (SatG M.R (YC M P.Y) IST.FinF v ↔ Sat M.R IST.FinF v))
    (hfine : ∀ y, In M y P.Y → AEU M P.U (fun i => In M y i))
    (htr : ∀ x y, In M y P.Y → In M x y → In M x P.Y)
    (hI : ∀ i, In M i P.I → In M i P.Y ∧ FinD M i)
    {B : Fm} {k : Nat} (hl : L0 B) (hf : FV (k + 2) B) (fs : Nat → M.D) (hfs : ∀ n, FnY M P.I P.Y (fs n)) :
    SS P (IST.idealAx B k) fs :=
  guard_introG _ _ k _ fs (fun hg =>
    have hlψ : L0 (IST.psiI B) := ⟨l0_m 0 2, l0_ren _ B hl⟩
    have hfψ : FV (k + 1) (IST.psiI B) := ⟨⟨Nat.zero_lt_succ _, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)), trivial⟩,
      fv_ren B (IST.uus_lt k) hf⟩
    match cparams P K fs hfs hg with
    | ⟨yv, cs, _, hcs, sw, hws⟩ =>
    have hcsF : ∀ n, FnY M P.I P.Y (cs n) := fun n => (hcs n).1
    ⟨fun hL =>
      have wit : ∀ i, In M i P.I → ∃ a, In M a P.Y ∧ Pid B (ext yv P.Y) i a := fun i0 hi0 =>
        match isC_ex P (hI i0 hi0).1 with
        | ⟨c0, hc0⟩ =>
          have h1 : SS P (IST.psiI B) (ext fs c0) := hL c0 hc0.1 (stu_const P hc0 (hI i0 hi0).1)
            ((finF_S P K hac hRF fs hfs hc0.1 hc0 (hI i0 hi0).1 (sim_refl M P.hIU hc0.1)).2 (hI i0 hi0).2)
          have h2 : SatG M.R (YC M P.Y) (IST.psiI B) (ext yv i0) :=
            (losC M P.hU P.hIU K hac P.hult P.hY (IST.psiI B) hlψ (ext cs c0) (ext yv i0) (fnY_ext P hcsF hc0.1)
              (fun n i hi => match n with
                | 0 => hc0.2 i hi
                | n + 1 => (hcs n).2 i hi)).1 ((E1 P hfs sw hws hfψ hc0.1).1 h1)
          match h2 with
          | ⟨a, ha, h3⟩ => ⟨a, ha, fun y0 hy0 hy0i => (eBG M.R _ B yv i0 a y0).1 (h3 y0 hy0 hy0i)⟩
      match choice_fam M (Pid B) (def_Pid B hl) K hac (ext yv P.Y) P.I P.Y wit with
      | ⟨f, hfF, hfP⟩ => ⟨f, hfF, fun _ hy hsty => match std_sim P hsty with
        | ⟨y0, cy, hy0, hcy, sy⟩ =>
          have hext : ∀ n, FnY M P.I P.Y (ext (ext cs f) cy n) := fnY_ext P (fnY_ext P hcsF hfF) hcy.1
          (ss_resp P (fnY_ext P (fnY_ext P hfs hfF) hcy.1) (fnY_ext P (fnY_ext P hfs hfF) hy) (fun n => match n with
              | 0 => sim_symm M P.hU sy
              | n + 1 => sim_ext P (fun m => sim_refl M P.hIU (hfs m)) hfF n)).1
            ((E2 P hfs sw hws hf hfF hcy.1).2
              ((los M K hac P.hU P.hult P.hY B hl (ext (ext cs f) cy) hext).2
                (aeu_mono M P.hU (hfine y0 hy0) (fun i hi hyi =>
                  have exv : ∃ a, In M a P.Y ∧ InG M f i a := hfF.1 i hi
                  let ai := K.ch (fun a => In M a P.Y ∧ InG M f i a) exv
                  have hai := K.ch_spec (fun a => In M a P.Y ∧ InG M f i a) exv
                  (pt_val M (τ := vecI3 M i P.I P.Y) hi B hl (ext (ext cs f) cy) hext (ext (ext yv ai) y0)
                    (fun n => match n with
                      | 0 => hcy.2 i hi
                      | 1 => hai.2
                      | n + 2 => (hcs n).2 i hi)).2 (hfP i ai hi hai.2 y0 hy0 hyi)))))⟩,
     fun ⟨x, hx, hR⟩ z hz hstz hfinz => match std_sim P hstz with
      | ⟨z0, _, hz0, hcz, sz⟩ =>
        have hfin0 : FinD M z0 := (finF_S P K hac hRF fs hfs hz hcz hz0 sz).1 hfinz
        ⟨x, hx, fun y hy hyz =>
          have hyc : AEU M P.U (fun i => ∀ a, InG M y i a → In M a z0) :=
            aeu_mono M P.hU (eu_resp M P.hU hy hz (sim_refl M P.hIU hy) sz hyz)
              (fun i hi p a ha => p a z0 ha (hcz.2 i hi))
          match fin_ae P K hfin0 hy hyc with
          | ⟨y0, hy0, hA⟩ => (eBG _ _ B fs z x y).2 (hR y hy ⟨y0, htr y0 z0 hz0 hy0, hA⟩)⟩⟩)

end IZ

end Found

#print axioms Found.IZ.cparams
#print axioms Found.IZ.fin_ae
#print axioms Found.IZ.def_Pid
#print axioms Found.IZ.finF_S
#print axioms Found.IZ.ideal_S
#print axioms Found.IZ.E1
#print axioms Found.IZ.E2
#print axioms Found.IZ.eBG

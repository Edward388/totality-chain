/-
  T330 piece 1089. found/Pnp1089 -- Kannan's theorem for Sigma_2 intersect Pi_2 on register
  machines (route (a)-3: every SigK k language is SigK (k + 1) (sig_lift), the complement of a
  SigK k language is SigK (k + 1) (compl_up, through sigK_fET of Pnp1086), and NP_RM is inside
  SigK 1. If every language L with L and its complement in SigK 2 had circuits of encoding length
  pe e n, every NP_RM language would (its complement is SigK 2 by compl_up); the Karp--Lipton
  collapse (Pnp1077) then puts the hard language H of Pnp1038 and its complement at the second
  level, so H would have such circuits -- a contradiction. No case split is used).

  sig_lift, compl_up, np_sig1, kannan_neg2.
    * not_not, sig_lift, compl_up, np_sig1, kannan_neg2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1086

namespace Found.Pnp1089

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Owf4 (InPrm InNPrm)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp914 (SigK)
open Found.Pnp1038 (SmallE)
open Found.Pnp267 (T)

theorem not_not (b : Bool) : (!!b) = b := by cases b <;> rfl

theorem sig_lift : forall (k : Nat) (L : List Bool -> Bool), SigK k L -> SigK (k + 1) L
  | 0, L, ⟨D, e, hD⟩ =>
    ⟨fun z => !(L (fET z)), .c 0,
      Found.Pnp1062.inP_bf _ (Found.Pnp1010.bf_not T _ (Found.Pnp1062.bf_dec L D e hD fET cf_fET)),
      fun x => ⟨fun h => ⟨[], Nat.zero_le _, by
          show (!!(L (fET (enc x [])))) = true
          rw [not_not, fET_enc]; exact h⟩,
        fun ⟨y, _, hy⟩ => by
          have h' : (!!(L (fET (enc x y)))) = true := hy
          rw [not_not, fET_enc] at h'
          exact h'⟩⟩
  | k + 1, L, ⟨V, b, hV, hL⟩ => ⟨V, b, sig_lift k V hV, hL⟩

theorem compl_up (k : Nat) (L : List Bool -> Bool) (h : SigK k L) : SigK (k + 1) (fun x => !(L x)) :=
  ⟨fun z => L (fET z), .c 0, Found.Pnp1086.sigK_fET k L h,
    fun x => ⟨fun hx => ⟨[], Nat.zero_le _, by
        show (!(L (fET (enc x [])))) = true
        rw [fET_enc]; exact hx⟩,
      fun ⟨y, _, hy⟩ => by
        have h' : (!(L (fET (enc x y)))) = true := hy
        rw [fET_enc] at h'
        exact h'⟩⟩

theorem np_sig1 (L : List Bool -> Bool) (h : InNPrm L) : SigK 1 L :=
  match h with
  | ⟨V, b, ⟨D, e, hD⟩, hL⟩ =>
    ⟨fun z => !(V z), b,
      Found.Pnp1062.inP_bf _ (Found.Pnp1010.bf_not T _
        (Found.Owf219.cf_ext T _ _ (Found.Pnp1062.bf_dec V D e hD (fun z => z) (Found.Owf219.cf_id T))
          (fun _ _ => rfl))),
      fun x => (hL x).trans ⟨fun ⟨y, hy, hv⟩ => ⟨y, hy, by show (!!(V (enc x y))) = true; rw [not_not]; exact hv⟩,
        fun ⟨y, hy, hv⟩ => ⟨y, hy, by
          have h' : (!!(V (enc x y))) = true := hv
          rw [not_not] at h'
          exact h'⟩⟩⟩

theorem kannan_neg2 (e : PE) (h : forall L, SigK 2 L -> SigK 2 (fun x => !(L x)) -> SmallE e L) : False :=
  match Found.Pnp1038.sig3_hard e with
  | ⟨H, h3, hn⟩ =>
    have KL := Found.Pnp1077.kl_sig3 e (fun L hL => h L (Found.Pnp1080.np_sig2 L hL) (compl_up 1 L (np_sig1 L hL)))
    have h2 : SigK 2 H := KL H h3
    hn (h H h2 (KL _ (compl_up 2 H h2)))

end Found.Pnp1089

#print axioms Found.Pnp1089.not_not
#print axioms Found.Pnp1089.sig_lift
#print axioms Found.Pnp1089.compl_up
#print axioms Found.Pnp1089.np_sig1
#print axioms Found.Pnp1089.kannan_neg2

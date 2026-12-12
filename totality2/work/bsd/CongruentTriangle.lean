/-
  bsd/CongruentTriangle.lean — T39 cycle 304 (goal G43): every rational point with y ≠ 0 on y² = x³ − n²x gives a
  rational right triangle of area n, so the n with a listed point are congruent numbers — with no citation (neither
  Nagell–Lutz nor torsion: only y ≠ 0 is used).

  Lean 4 core plus lib/IntRing (lib_int), bsd/CongruentPoints5/6/7, bsd/Rank2Cert (rfl). For x = X/b², y = c/b³:
      A = X² − n²b⁴,  B = 2nXb²,  C = X² + n²b⁴,  D = cb:   A² + B² = C²,  A·B = 2n·D²
  (tri_of_point, a polynomial identity on the curve), i.e. sides |A|/D, |B|/D, C/D and area n.
    congruent n        ∃ A B C D, D > 0, A² + B² = C², A·B = 2n D²   (A, B, C, D ∈ ℕ)
    cert, cert_sound   the Nat certificate of a listed point, checked by rfl, implies congruent n
    congruent0/5/6/7, congruent_rank2   every n of CongruentPoints (pts0), 5, 6, 7 and Rank2Cert is congruent
-/
import lib.IntRing
import bsd.Rank2Cert
import bsd.CongruentPoints6
import bsd.CongruentPoints7
import bsd.CongruentPoints8
import bsd.Rank2Cert2
import bsd.CongruentPoints805
import bsd.Rank2Cert796
import bsd.CongruentPoints804
import bsd.Rank2Cert795
import bsd.CongruentPoints803
import bsd.Rank2Cert794
import bsd.CongruentPoints802
import bsd.Rank2Cert793
import bsd.CongruentPoints801
import bsd.Rank2Cert792
import bsd.CongruentPoints800
import bsd.Rank2Cert791
import bsd.CongruentPoints799
import bsd.Rank2Cert790
import bsd.CongruentPoints798
import bsd.Rank2Cert789
import bsd.CongruentPoints797
import bsd.Rank2Cert788
import bsd.CongruentPoints796
import bsd.Rank2Cert787
import bsd.CongruentPoints795
import bsd.Rank2Cert786
import bsd.CongruentPoints794
import bsd.Rank2Cert785
import bsd.CongruentPoints793
import bsd.Rank2Cert784
import bsd.CongruentPoints792
import bsd.Rank2Cert783
import bsd.CongruentPoints791
import bsd.Rank2Cert782
import bsd.CongruentPoints790
import bsd.Rank2Cert781
import bsd.CongruentPoints789
import bsd.Rank2Cert780
import bsd.CongruentPoints788
import bsd.Rank2Cert779
import bsd.CongruentPoints787
import bsd.Rank2Cert778
import bsd.CongruentPoints786
import bsd.Rank2Cert777
import bsd.CongruentPoints785
import bsd.Rank2Cert776
import bsd.CongruentPoints784
import bsd.Rank2Cert775
import bsd.CongruentPoints783
import bsd.Rank2Cert774
import bsd.HeegnerPoints1
import bsd.CongruentPoints782
import bsd.Rank2Cert773
import bsd.CongruentPoints781
import bsd.Rank2Cert772
import bsd.CongruentPoints780
import bsd.Rank2Cert771
import bsd.CongruentPoints779
import bsd.Rank2Cert770
import bsd.CongruentPoints778
import bsd.Rank2Cert769
import bsd.CongruentPoints777
import bsd.Rank2Cert768
import bsd.CongruentPoints776
import bsd.Rank2Cert767
import bsd.CongruentPoints775
import bsd.Rank2Cert766
import bsd.CongruentPoints774
import bsd.Rank2Cert765
import bsd.CongruentPoints773
import bsd.Rank2Cert764
import bsd.CongruentPoints772
import bsd.Rank2Cert763
import bsd.CongruentPoints771
import bsd.Rank2Cert762
import bsd.CongruentPoints770
import bsd.Rank2Cert761
import bsd.CongruentPoints769
import bsd.Rank2Cert760
import bsd.CongruentPoints768
import bsd.Rank2Cert759
import bsd.CongruentPoints767
import bsd.Rank2Cert758
import bsd.CongruentPoints766
import bsd.Rank2Cert757
import bsd.CongruentPoints765
import bsd.Rank2Cert756
import bsd.CongruentPoints764
import bsd.Rank2Cert755
import bsd.CongruentPoints763
import bsd.Rank2Cert754
import bsd.CongruentPoints762
import bsd.Rank2Cert753
import bsd.CongruentPoints761
import bsd.Rank2Cert752
import bsd.CongruentPoints760
import bsd.Rank2Cert751
import bsd.CongruentPoints759
import bsd.Rank2Cert750
import bsd.CongruentPoints758
import bsd.Rank2Cert749
import bsd.CongruentPoints757
import bsd.Rank2Cert748
import bsd.CongruentPoints756
import bsd.Rank2Cert747
import bsd.CongruentPoints755
import bsd.Rank2Cert746
import bsd.CongruentPoints754
import bsd.Rank2Cert745
import bsd.CongruentPoints753
import bsd.Rank2Cert744
import bsd.CongruentPoints752
import bsd.Rank2Cert743
import bsd.CongruentPoints751
import bsd.Rank2Cert742
import bsd.CongruentPoints750
import bsd.Rank2Cert741
import bsd.CongruentPoints749
import bsd.Rank2Cert740
import bsd.CongruentPoints748
import bsd.Rank2Cert739
import bsd.CongruentPoints747
import bsd.Rank2Cert738
import bsd.CongruentPoints746
import bsd.Rank2Cert737
import bsd.CongruentPoints745
import bsd.Rank2Cert736
import bsd.CongruentPoints744
import bsd.Rank2Cert735
import bsd.CongruentPoints743
import bsd.Rank2Cert734
import bsd.CongruentPoints742
import bsd.Rank2Cert733
import bsd.CongruentPoints741
import bsd.Rank2Cert732
import bsd.CongruentPoints740
import bsd.Rank2Cert731
import bsd.CongruentPoints739
import bsd.Rank2Cert730
import bsd.CongruentPoints738
import bsd.Rank2Cert729
import bsd.CongruentPoints737
import bsd.Rank2Cert728
import bsd.CongruentPoints736
import bsd.Rank2Cert727
import bsd.CongruentPoints735
import bsd.Rank2Cert726
import bsd.CongruentPoints734
import bsd.Rank2Cert725
import bsd.CongruentPoints733
import bsd.Rank2Cert724
import bsd.CongruentPoints732
import bsd.Rank2Cert723
import bsd.CongruentPoints731
import bsd.Rank2Cert722
import bsd.CongruentPoints730
import bsd.Rank2Cert721
import bsd.CongruentPoints729
import bsd.Rank2Cert720
import bsd.CongruentPoints728
import bsd.Rank2Cert719
import bsd.CongruentPoints727
import bsd.Rank2Cert718
import bsd.CongruentPoints726
import bsd.Rank2Cert717
import bsd.CongruentPoints725
import bsd.Rank2Cert716
import bsd.CongruentPoints724
import bsd.Rank2Cert715
import bsd.CongruentPoints723
import bsd.Rank2Cert714
import bsd.CongruentPoints722
import bsd.Rank2Cert713
import bsd.CongruentPoints721
import bsd.Rank2Cert712
import bsd.CongruentPoints720
import bsd.Rank2Cert711
import bsd.CongruentPoints719
import bsd.Rank2Cert710
import bsd.CongruentPoints718
import bsd.Rank2Cert709
import bsd.CongruentPoints717
import bsd.Rank2Cert708
import bsd.CongruentPoints716
import bsd.Rank2Cert707
import bsd.CongruentPoints715
import bsd.Rank2Cert706
import bsd.CongruentPoints714
import bsd.Rank2Cert705
import bsd.CongruentPoints713
import bsd.Rank2Cert704
import bsd.CongruentPoints712
import bsd.Rank2Cert703
import bsd.CongruentPoints711
import bsd.Rank2Cert702
import bsd.CongruentPoints710
import bsd.Rank2Cert701
import bsd.CongruentPoints709
import bsd.Rank2Cert700
import bsd.CongruentPoints708
import bsd.Rank2Cert699
import bsd.CongruentPoints707
import bsd.Rank2Cert698
import bsd.CongruentPoints706
import bsd.Rank2Cert697
import bsd.CongruentPoints705
import bsd.Rank2Cert696
import bsd.CongruentPoints704
import bsd.Rank2Cert695
import bsd.CongruentPoints703
import bsd.Rank2Cert694
import bsd.CongruentPoints702
import bsd.Rank2Cert693
import bsd.CongruentPoints701
import bsd.Rank2Cert692
import bsd.CongruentPoints700
import bsd.Rank2Cert691
import bsd.CongruentPoints699
import bsd.Rank2Cert690
import bsd.CongruentPoints698
import bsd.Rank2Cert689
import bsd.CongruentPoints697
import bsd.Rank2Cert688
import bsd.CongruentPoints696
import bsd.Rank2Cert687
import bsd.CongruentPoints695
import bsd.Rank2Cert686
import bsd.CongruentPoints694
import bsd.Rank2Cert685
import bsd.CongruentPoints693
import bsd.Rank2Cert684
import bsd.CongruentPoints692
import bsd.Rank2Cert683
import bsd.CongruentPoints691
import bsd.Rank2Cert682
import bsd.CongruentPoints690
import bsd.Rank2Cert681
import bsd.CongruentPoints689
import bsd.Rank2Cert680
import bsd.CongruentPoints688
import bsd.Rank2Cert679
import bsd.CongruentPoints687
import bsd.Rank2Cert678
import bsd.CongruentPoints686
import bsd.Rank2Cert677
import bsd.CongruentPoints685
import bsd.Rank2Cert676
import bsd.CongruentPoints684
import bsd.Rank2Cert675
import bsd.CongruentPoints683
import bsd.Rank2Cert674
import bsd.CongruentPoints682
import bsd.Rank2Cert673
import bsd.CongruentPoints681
import bsd.Rank2Cert672
import bsd.CongruentPoints680
import bsd.Rank2Cert671
import bsd.CongruentPoints679
import bsd.Rank2Cert670
import bsd.CongruentPoints678
import bsd.Rank2Cert669
import bsd.CongruentPoints677
import bsd.Rank2Cert668
import bsd.CongruentPoints676
import bsd.Rank2Cert667
import bsd.CongruentPoints675
import bsd.Rank2Cert666
import bsd.CongruentPoints674
import bsd.Rank2Cert665
import bsd.CongruentPoints673
import bsd.Rank2Cert664
import bsd.CongruentPoints672
import bsd.Rank2Cert663
import bsd.CongruentPoints671
import bsd.Rank2Cert662
import bsd.CongruentPoints670
import bsd.Rank2Cert661
import bsd.CongruentPoints669
import bsd.Rank2Cert660
import bsd.CongruentPoints668
import bsd.Rank2Cert659
import bsd.CongruentPoints667
import bsd.Rank2Cert658
import bsd.CongruentPoints666
import bsd.Rank2Cert657
import bsd.CongruentPoints665
import bsd.Rank2Cert656
import bsd.CongruentPoints664
import bsd.Rank2Cert655
import bsd.CongruentPoints663
import bsd.Rank2Cert654
import bsd.CongruentPoints662
import bsd.Rank2Cert653
import bsd.CongruentPoints661
import bsd.Rank2Cert652
import bsd.CongruentPoints660
import bsd.Rank2Cert651
import bsd.CongruentPoints659
import bsd.Rank2Cert650
import bsd.CongruentPoints658
import bsd.Rank2Cert649
import bsd.CongruentPoints657
import bsd.Rank2Cert648
import bsd.CongruentPoints656
import bsd.Rank2Cert647
import bsd.CongruentPoints655
import bsd.Rank2Cert646
import bsd.CongruentPoints654
import bsd.Rank2Cert645
import bsd.CongruentPoints653
import bsd.Rank2Cert644
import bsd.CongruentPoints652
import bsd.Rank2Cert643
import bsd.CongruentPoints651
import bsd.Rank2Cert642
import bsd.CongruentPoints650
import bsd.Rank2Cert641
import bsd.CongruentPoints649
import bsd.Rank2Cert640
import bsd.CongruentPoints648
import bsd.Rank2Cert639
import bsd.CongruentPoints647
import bsd.Rank2Cert638
import bsd.CongruentPoints646
import bsd.Rank2Cert637
import bsd.CongruentPoints645
import bsd.Rank2Cert636
import bsd.CongruentPoints644
import bsd.Rank2Cert635
import bsd.CongruentPoints643
import bsd.Rank2Cert634
import bsd.CongruentPoints642
import bsd.Rank2Cert633
import bsd.CongruentPoints641
import bsd.Rank2Cert632
import bsd.CongruentPoints640
import bsd.Rank2Cert631
import bsd.CongruentPoints639
import bsd.Rank2Cert630
import bsd.CongruentPoints638
import bsd.Rank2Cert629
import bsd.CongruentPoints637
import bsd.Rank2Cert628
import bsd.CongruentPoints636
import bsd.Rank2Cert627
import bsd.CongruentPoints635
import bsd.Rank2Cert626
import bsd.CongruentPoints634
import bsd.Rank2Cert625
import bsd.CongruentPoints633
import bsd.Rank2Cert624
import bsd.CongruentPoints632
import bsd.Rank2Cert623
import bsd.CongruentPoints631
import bsd.Rank2Cert622
import bsd.CongruentPoints630
import bsd.Rank2Cert621
import bsd.CongruentPoints629
import bsd.Rank2Cert620
import bsd.CongruentPoints628
import bsd.Rank2Cert619
import bsd.CongruentPoints627
import bsd.Rank2Cert618
import bsd.CongruentPoints626
import bsd.Rank2Cert617
import bsd.CongruentPoints625
import bsd.Rank2Cert616
import bsd.CongruentPoints624
import bsd.Rank2Cert615
import bsd.CongruentPoints623
import bsd.Rank2Cert614
import bsd.CongruentPoints622
import bsd.Rank2Cert613
import bsd.CongruentPoints621
import bsd.Rank2Cert612
import bsd.CongruentPoints620
import bsd.Rank2Cert611
import bsd.CongruentPoints619
import bsd.Rank2Cert610
import bsd.CongruentPoints618
import bsd.Rank2Cert609
import bsd.CongruentPoints617
import bsd.Rank2Cert608
import bsd.CongruentPoints616
import bsd.Rank2Cert607
import bsd.CongruentPoints615
import bsd.Rank2Cert606
import bsd.CongruentPoints614
import bsd.Rank2Cert605
import bsd.CongruentPoints613
import bsd.Rank2Cert604
import bsd.CongruentPoints612
import bsd.Rank2Cert603
import bsd.CongruentPoints611
import bsd.Rank2Cert602
import bsd.CongruentPoints610
import bsd.Rank2Cert601
import bsd.CongruentPoints609
import bsd.Rank2Cert600
import bsd.CongruentPoints608
import bsd.Rank2Cert599
import bsd.CongruentPoints607
import bsd.Rank2Cert598
import bsd.CongruentPoints606
import bsd.Rank2Cert597
import bsd.CongruentPoints605
import bsd.Rank2Cert596
import bsd.CongruentPoints604
import bsd.Rank2Cert595
import bsd.CongruentPoints603
import bsd.Rank2Cert594
import bsd.CongruentPoints602
import bsd.Rank2Cert593
import bsd.CongruentPoints601
import bsd.Rank2Cert592
import bsd.CongruentPoints600
import bsd.Rank2Cert591
import bsd.CongruentPoints599
import bsd.Rank2Cert590
import bsd.CongruentPoints598
import bsd.Rank2Cert589
import bsd.CongruentPoints597
import bsd.Rank2Cert588
import bsd.CongruentPoints596
import bsd.Rank2Cert587
import bsd.CongruentPoints595
import bsd.Rank2Cert586
import bsd.CongruentPoints594
import bsd.Rank2Cert585
import bsd.CongruentPoints593
import bsd.Rank2Cert584
import bsd.CongruentPoints592
import bsd.Rank2Cert583
import bsd.CongruentPoints591
import bsd.Rank2Cert582
import bsd.CongruentPoints590
import bsd.Rank2Cert581
import bsd.CongruentPoints589
import bsd.Rank2Cert580
import bsd.CongruentPoints588
import bsd.Rank2Cert579
import bsd.CongruentPoints587
import bsd.Rank2Cert578
import bsd.CongruentPoints586
import bsd.Rank2Cert577
import bsd.CongruentPoints585
import bsd.Rank2Cert576
import bsd.CongruentPoints584
import bsd.Rank2Cert575
import bsd.CongruentPoints583
import bsd.Rank2Cert574
import bsd.CongruentPoints582
import bsd.Rank2Cert573
import bsd.CongruentPoints581
import bsd.Rank2Cert572
import bsd.CongruentPoints580
import bsd.Rank2Cert571
import bsd.CongruentPoints579
import bsd.Rank2Cert570
import bsd.CongruentPoints578
import bsd.Rank2Cert569
import bsd.CongruentPoints577
import bsd.Rank2Cert568
import bsd.CongruentPoints576
import bsd.Rank2Cert567
import bsd.CongruentPoints575
import bsd.Rank2Cert566
import bsd.CongruentPoints574
import bsd.Rank2Cert565
import bsd.CongruentPoints573
import bsd.Rank2Cert564
import bsd.CongruentPoints572
import bsd.Rank2Cert563
import bsd.CongruentPoints571
import bsd.Rank2Cert562
import bsd.CongruentPoints570
import bsd.Rank2Cert561
import bsd.CongruentPoints569
import bsd.Rank2Cert560
import bsd.CongruentPoints568
import bsd.Rank2Cert559
import bsd.CongruentPoints567
import bsd.Rank2Cert558
import bsd.CongruentPoints566
import bsd.Rank2Cert557
import bsd.CongruentPoints565
import bsd.Rank2Cert556
import bsd.CongruentPoints564
import bsd.Rank2Cert555
import bsd.CongruentPoints563
import bsd.Rank2Cert554
import bsd.CongruentPoints562
import bsd.Rank2Cert553
import bsd.CongruentPoints561
import bsd.Rank2Cert552
import bsd.CongruentPoints560
import bsd.Rank2Cert551
import bsd.CongruentPoints559
import bsd.Rank2Cert550
import bsd.CongruentPoints558
import bsd.Rank2Cert549
import bsd.CongruentPoints557
import bsd.Rank2Cert548
import bsd.CongruentPoints556
import bsd.Rank2Cert547
import bsd.CongruentPoints555
import bsd.Rank2Cert546
import bsd.CongruentPoints554
import bsd.Rank2Cert545
import bsd.CongruentPoints553
import bsd.Rank2Cert544
import bsd.CongruentPoints552
import bsd.Rank2Cert543
import bsd.CongruentPoints551
import bsd.Rank2Cert542
import bsd.CongruentPoints550
import bsd.Rank2Cert541
import bsd.CongruentPoints549
import bsd.Rank2Cert540
import bsd.CongruentPoints548
import bsd.Rank2Cert539
import bsd.CongruentPoints547
import bsd.Rank2Cert538
import bsd.CongruentPoints546
import bsd.Rank2Cert537
import bsd.CongruentPoints545
import bsd.Rank2Cert536
import bsd.CongruentPoints544
import bsd.Rank2Cert535
import bsd.CongruentPoints543
import bsd.Rank2Cert534
import bsd.CongruentPoints542
import bsd.Rank2Cert533
import bsd.CongruentPoints541
import bsd.Rank2Cert532
import bsd.CongruentPoints540
import bsd.Rank2Cert531
import bsd.CongruentPoints539
import bsd.Rank2Cert530
import bsd.CongruentPoints538
import bsd.Rank2Cert529
import bsd.CongruentPoints537
import bsd.Rank2Cert528
import bsd.CongruentPoints536
import bsd.Rank2Cert527
import bsd.CongruentPoints535
import bsd.Rank2Cert526
import bsd.CongruentPoints534
import bsd.Rank2Cert525
import bsd.CongruentPoints533
import bsd.Rank2Cert524
import bsd.CongruentPoints532
import bsd.Rank2Cert523
import bsd.CongruentPoints531
import bsd.Rank2Cert522
import bsd.CongruentPoints530
import bsd.Rank2Cert521
import bsd.CongruentPoints529
import bsd.Rank2Cert520
import bsd.CongruentPoints528
import bsd.Rank2Cert519
import bsd.CongruentPoints527
import bsd.Rank2Cert518
import bsd.CongruentPoints526
import bsd.Rank2Cert517
import bsd.CongruentPoints525
import bsd.Rank2Cert516
import bsd.CongruentPoints524
import bsd.Rank2Cert515
import bsd.CongruentPoints523
import bsd.Rank2Cert514
import bsd.CongruentPoints522
import bsd.Rank2Cert513
import bsd.CongruentPoints521
import bsd.Rank2Cert512
import bsd.CongruentPoints520
import bsd.Rank2Cert511
import bsd.CongruentPoints519
import bsd.Rank2Cert510
import bsd.CongruentPoints518
import bsd.Rank2Cert509
import bsd.CongruentPoints517
import bsd.Rank2Cert508
import bsd.CongruentPoints516
import bsd.Rank2Cert507
import bsd.CongruentPoints515
import bsd.Rank2Cert506
import bsd.CongruentPoints514
import bsd.Rank2Cert505
import bsd.CongruentPoints513
import bsd.Rank2Cert504
import bsd.CongruentPoints512
import bsd.Rank2Cert503
import bsd.CongruentPoints511
import bsd.Rank2Cert502
import bsd.CongruentPoints510
import bsd.Rank2Cert501
import bsd.CongruentPoints509
import bsd.Rank2Cert500
import bsd.CongruentPoints508
import bsd.Rank2Cert499
import bsd.CongruentPoints507
import bsd.Rank2Cert498
import bsd.CongruentPoints506
import bsd.Rank2Cert497
import bsd.CongruentPoints505
import bsd.Rank2Cert496
import bsd.CongruentPoints504
import bsd.Rank2Cert495
import bsd.CongruentPoints503
import bsd.Rank2Cert494
import bsd.CongruentPoints502
import bsd.Rank2Cert493
import bsd.CongruentPoints501
import bsd.Rank2Cert492
import bsd.CongruentPoints500
import bsd.Rank2Cert491
import bsd.CongruentPoints499
import bsd.Rank2Cert490
import bsd.CongruentPoints498
import bsd.Rank2Cert489
import bsd.CongruentPoints497
import bsd.Rank2Cert488
import bsd.CongruentPoints496
import bsd.Rank2Cert487
import bsd.CongruentPoints495
import bsd.Rank2Cert486
import bsd.CongruentPoints494
import bsd.Rank2Cert485
import bsd.CongruentPoints493
import bsd.Rank2Cert484
import bsd.CongruentPoints492
import bsd.Rank2Cert483
import bsd.CongruentPoints491
import bsd.Rank2Cert482
import bsd.CongruentPoints490
import bsd.Rank2Cert481
import bsd.CongruentPoints489
import bsd.Rank2Cert480
import bsd.CongruentPoints488
import bsd.Rank2Cert479
import bsd.CongruentPoints487
import bsd.Rank2Cert478
import bsd.CongruentPoints486
import bsd.Rank2Cert477
import bsd.CongruentPoints485
import bsd.Rank2Cert476
import bsd.CongruentPoints484
import bsd.Rank2Cert475
import bsd.CongruentPoints483
import bsd.Rank2Cert474
import bsd.CongruentPoints482
import bsd.Rank2Cert473
import bsd.CongruentPoints481
import bsd.Rank2Cert472
import bsd.CongruentPoints480
import bsd.Rank2Cert471
import bsd.CongruentPoints479
import bsd.Rank2Cert470
import bsd.CongruentPoints478
import bsd.Rank2Cert469
import bsd.CongruentPoints477
import bsd.Rank2Cert468
import bsd.CongruentPoints476
import bsd.Rank2Cert467
import bsd.CongruentPoints475
import bsd.Rank2Cert466
import bsd.CongruentPoints474
import bsd.Rank2Cert465
import bsd.CongruentPoints473
import bsd.Rank2Cert464
import bsd.CongruentPoints472
import bsd.Rank2Cert463
import bsd.CongruentPoints471
import bsd.Rank2Cert462
import bsd.CongruentPoints470
import bsd.Rank2Cert461
import bsd.CongruentPoints469
import bsd.Rank2Cert460
import bsd.CongruentPoints468
import bsd.Rank2Cert459
import bsd.CongruentPoints467
import bsd.Rank2Cert458
import bsd.CongruentPoints466
import bsd.Rank2Cert457
import bsd.CongruentPoints465
import bsd.Rank2Cert456
import bsd.CongruentPoints464
import bsd.Rank2Cert455
import bsd.CongruentPoints463
import bsd.Rank2Cert454
import bsd.CongruentPoints462
import bsd.Rank2Cert453
import bsd.CongruentPoints461
import bsd.Rank2Cert452
import bsd.CongruentPoints460
import bsd.Rank2Cert451
import bsd.CongruentPoints459
import bsd.Rank2Cert450
import bsd.CongruentPoints458
import bsd.Rank2Cert449
import bsd.CongruentPoints457
import bsd.Rank2Cert448
import bsd.CongruentPoints456
import bsd.Rank2Cert447
import bsd.CongruentPoints455
import bsd.Rank2Cert446
import bsd.CongruentPoints454
import bsd.Rank2Cert445
import bsd.CongruentPoints453
import bsd.Rank2Cert444
import bsd.CongruentPoints452
import bsd.Rank2Cert443
import bsd.CongruentPoints451
import bsd.Rank2Cert442
import bsd.CongruentPoints450
import bsd.Rank2Cert441
import bsd.CongruentPoints449
import bsd.Rank2Cert440
import bsd.CongruentPoints448
import bsd.Rank2Cert439
import bsd.CongruentPoints447
import bsd.Rank2Cert438
import bsd.CongruentPoints446
import bsd.Rank2Cert437
import bsd.CongruentPoints445
import bsd.Rank2Cert436
import bsd.CongruentPoints444
import bsd.Rank2Cert435
import bsd.CongruentPoints443
import bsd.Rank2Cert434
import bsd.CongruentPoints442
import bsd.Rank2Cert433
import bsd.CongruentPoints441
import bsd.Rank2Cert432
import bsd.CongruentPoints440
import bsd.Rank2Cert431
import bsd.CongruentPoints439
import bsd.Rank2Cert430
import bsd.CongruentPoints438
import bsd.Rank2Cert429
import bsd.CongruentPoints437
import bsd.Rank2Cert428
import bsd.CongruentPoints436
import bsd.Rank2Cert427
import bsd.CongruentPoints435
import bsd.Rank2Cert426
import bsd.CongruentPoints434
import bsd.Rank2Cert425
import bsd.CongruentPoints433
import bsd.Rank2Cert424
import bsd.CongruentPoints432
import bsd.Rank2Cert423
import bsd.CongruentPoints431
import bsd.Rank2Cert422
import bsd.CongruentPoints430
import bsd.Rank2Cert421
import bsd.CongruentPoints429
import bsd.Rank2Cert420
import bsd.CongruentPoints428
import bsd.Rank2Cert419
import bsd.CongruentPoints427
import bsd.Rank2Cert418
import bsd.CongruentPoints426
import bsd.Rank2Cert417
import bsd.CongruentPoints425
import bsd.Rank2Cert416
import bsd.CongruentPoints424
import bsd.Rank2Cert415
import bsd.CongruentPoints423
import bsd.Rank2Cert414
import bsd.CongruentPoints422
import bsd.Rank2Cert413
import bsd.CongruentPoints421
import bsd.Rank2Cert412
import bsd.CongruentPoints420
import bsd.Rank2Cert411
import bsd.CongruentPoints419
import bsd.Rank2Cert410
import bsd.CongruentPoints418
import bsd.Rank2Cert409
import bsd.CongruentPoints417
import bsd.Rank2Cert408
import bsd.CongruentPoints416
import bsd.Rank2Cert407
import bsd.CongruentPoints415
import bsd.Rank2Cert406
import bsd.CongruentPoints414
import bsd.Rank2Cert405
import bsd.CongruentPoints413
import bsd.Rank2Cert404
import bsd.CongruentPoints412
import bsd.Rank2Cert403
import bsd.CongruentPoints411
import bsd.Rank2Cert402
import bsd.CongruentPoints410
import bsd.Rank2Cert401
import bsd.CongruentPoints409
import bsd.Rank2Cert400
import bsd.CongruentPoints408
import bsd.Rank2Cert399
import bsd.CongruentPoints407
import bsd.Rank2Cert398
import bsd.CongruentPoints406
import bsd.Rank2Cert397
import bsd.CongruentPoints405
import bsd.Rank2Cert396
import bsd.CongruentPoints404
import bsd.Rank2Cert395
import bsd.CongruentPoints403
import bsd.Rank2Cert394
import bsd.CongruentPoints402
import bsd.Rank2Cert393
import bsd.CongruentPoints401
import bsd.Rank2Cert392
import bsd.CongruentPoints400
import bsd.Rank2Cert391
import bsd.CongruentPoints399
import bsd.Rank2Cert390
import bsd.CongruentPoints398
import bsd.Rank2Cert389
import bsd.CongruentPoints397
import bsd.Rank2Cert388
import bsd.CongruentPoints396
import bsd.Rank2Cert387
import bsd.CongruentPoints395
import bsd.Rank2Cert386
import bsd.CongruentPoints394
import bsd.Rank2Cert385
import bsd.CongruentPoints393
import bsd.Rank2Cert384
import bsd.CongruentPoints392
import bsd.Rank2Cert383
import bsd.CongruentPoints391
import bsd.Rank2Cert382
import bsd.CongruentPoints390
import bsd.Rank2Cert381
import bsd.CongruentPoints389
import bsd.Rank2Cert380
import bsd.CongruentPoints388
import bsd.Rank2Cert379
import bsd.CongruentPoints387
import bsd.Rank2Cert378
import bsd.CongruentPoints386
import bsd.Rank2Cert377
import bsd.CongruentPoints385
import bsd.Rank2Cert376
import bsd.CongruentPoints384
import bsd.Rank2Cert375
import bsd.CongruentPoints383
import bsd.Rank2Cert374
import bsd.CongruentPoints382
import bsd.Rank2Cert373
import bsd.CongruentPoints381
import bsd.Rank2Cert372
import bsd.CongruentPoints380
import bsd.Rank2Cert371
import bsd.CongruentPoints379
import bsd.Rank2Cert370
import bsd.CongruentPoints378
import bsd.Rank2Cert369
import bsd.CongruentPoints377
import bsd.Rank2Cert368
import bsd.CongruentPoints376
import bsd.Rank2Cert367
import bsd.CongruentPoints375
import bsd.Rank2Cert366
import bsd.CongruentPoints374
import bsd.Rank2Cert365
import bsd.CongruentPoints373
import bsd.Rank2Cert364
import bsd.CongruentPoints372
import bsd.Rank2Cert363
import bsd.CongruentPoints371
import bsd.Rank2Cert362
import bsd.CongruentPoints370
import bsd.Rank2Cert361
import bsd.CongruentPoints369
import bsd.Rank2Cert360
import bsd.CongruentPoints368
import bsd.Rank2Cert359
import bsd.CongruentPoints367
import bsd.Rank2Cert358
import bsd.CongruentPoints366
import bsd.Rank2Cert357
import bsd.CongruentPoints365
import bsd.Rank2Cert356
import bsd.CongruentPoints364
import bsd.Rank2Cert355
import bsd.CongruentPoints363
import bsd.Rank2Cert354
import bsd.CongruentPoints362
import bsd.Rank2Cert353
import bsd.CongruentPoints361
import bsd.Rank2Cert352
import bsd.CongruentPoints360
import bsd.Rank2Cert351
import bsd.CongruentPoints359
import bsd.Rank2Cert350
import bsd.CongruentPoints358
import bsd.Rank2Cert349
import bsd.CongruentPoints357
import bsd.Rank2Cert348
import bsd.CongruentPoints356
import bsd.Rank2Cert347
import bsd.CongruentPoints355
import bsd.Rank2Cert346
import bsd.CongruentPoints354
import bsd.Rank2Cert345
import bsd.CongruentPoints353
import bsd.Rank2Cert344
import bsd.CongruentPoints352
import bsd.Rank2Cert343
import bsd.CongruentPoints351
import bsd.Rank2Cert342
import bsd.CongruentPoints350
import bsd.Rank2Cert341
import bsd.CongruentPoints349
import bsd.Rank2Cert340
import bsd.CongruentPoints348
import bsd.Rank2Cert339
import bsd.CongruentPoints347
import bsd.Rank2Cert338
import bsd.CongruentPoints346
import bsd.Rank2Cert337
import bsd.CongruentPoints345
import bsd.Rank2Cert336
import bsd.CongruentPoints344
import bsd.Rank2Cert335
import bsd.CongruentPoints343
import bsd.Rank2Cert334
import bsd.CongruentPoints342
import bsd.Rank2Cert333
import bsd.CongruentPoints341
import bsd.Rank2Cert332
import bsd.CongruentPoints340
import bsd.Rank2Cert331
import bsd.CongruentPoints339
import bsd.Rank2Cert330
import bsd.CongruentPoints338
import bsd.Rank2Cert329
import bsd.CongruentPoints337
import bsd.Rank2Cert328
import bsd.CongruentPoints336
import bsd.Rank2Cert327
import bsd.CongruentPoints335
import bsd.Rank2Cert326
import bsd.CongruentPoints334
import bsd.Rank2Cert325
import bsd.CongruentPoints333
import bsd.Rank2Cert324
import bsd.CongruentPoints332
import bsd.Rank2Cert323
import bsd.CongruentPoints331
import bsd.Rank2Cert322
import bsd.CongruentPoints330
import bsd.Rank2Cert321
import bsd.CongruentPoints329
import bsd.Rank2Cert320
import bsd.CongruentPoints328
import bsd.Rank2Cert319
import bsd.CongruentPoints327
import bsd.Rank2Cert318
import bsd.CongruentPoints326
import bsd.Rank2Cert317
import bsd.CongruentPoints325
import bsd.Rank2Cert316
import bsd.CongruentPoints324
import bsd.Rank2Cert315
import bsd.CongruentPoints323
import bsd.Rank2Cert314
import bsd.CongruentPoints322
import bsd.Rank2Cert313
import bsd.CongruentPoints321
import bsd.Rank2Cert312
import bsd.CongruentPoints320
import bsd.Rank2Cert311
import bsd.CongruentPoints319
import bsd.Rank2Cert310
import bsd.CongruentPoints318
import bsd.Rank2Cert309
import bsd.CongruentPoints317
import bsd.Rank2Cert308
import bsd.CongruentPoints316
import bsd.Rank2Cert307
import bsd.CongruentPoints315
import bsd.Rank2Cert306
import bsd.CongruentPoints314
import bsd.Rank2Cert305
import bsd.CongruentPoints313
import bsd.Rank2Cert304
import bsd.CongruentPoints312
import bsd.Rank2Cert303
import bsd.CongruentPoints311
import bsd.Rank2Cert302
import bsd.CongruentPoints310
import bsd.Rank2Cert301
import bsd.CongruentPoints309
import bsd.Rank2Cert300
import bsd.CongruentPoints308
import bsd.Rank2Cert299
import bsd.CongruentPoints307
import bsd.Rank2Cert298
import bsd.CongruentPoints306
import bsd.Rank2Cert297
import bsd.CongruentPoints305
import bsd.Rank2Cert296
import bsd.CongruentPoints304
import bsd.Rank2Cert295
import bsd.CongruentPoints303
import bsd.Rank2Cert294
import bsd.CongruentPoints302
import bsd.Rank2Cert293
import bsd.CongruentPoints301
import bsd.Rank2Cert292
import bsd.CongruentPoints300
import bsd.Rank2Cert291
import bsd.CongruentPoints299
import bsd.Rank2Cert290
import bsd.CongruentPoints298
import bsd.Rank2Cert289
import bsd.CongruentPoints297
import bsd.Rank2Cert288
import bsd.CongruentPoints296
import bsd.Rank2Cert287
import bsd.CongruentPoints295
import bsd.Rank2Cert286
import bsd.CongruentPoints294
import bsd.Rank2Cert285
import bsd.CongruentPoints293
import bsd.Rank2Cert284
import bsd.CongruentPoints292
import bsd.Rank2Cert283
import bsd.CongruentPoints291
import bsd.Rank2Cert282
import bsd.CongruentPoints290
import bsd.Rank2Cert281
import bsd.CongruentPoints289
import bsd.Rank2Cert280
import bsd.CongruentPoints288
import bsd.Rank2Cert279
import bsd.CongruentPoints287
import bsd.Rank2Cert278
import bsd.CongruentPoints286
import bsd.Rank2Cert277
import bsd.CongruentPoints285
import bsd.Rank2Cert276
import bsd.CongruentPoints284
import bsd.Rank2Cert275
import bsd.CongruentPoints283
import bsd.Rank2Cert274
import bsd.CongruentPoints282
import bsd.Rank2Cert273
import bsd.CongruentPoints281
import bsd.Rank2Cert272
import bsd.CongruentPoints280
import bsd.Rank2Cert271
import bsd.CongruentPoints279
import bsd.Rank2Cert270
import bsd.CongruentPoints278
import bsd.Rank2Cert269
import bsd.CongruentPoints277
import bsd.Rank2Cert268
import bsd.CongruentPoints276
import bsd.Rank2Cert267
import bsd.CongruentPoints275
import bsd.Rank2Cert266
import bsd.CongruentPoints274
import bsd.Rank2Cert265
import bsd.CongruentPoints273
import bsd.Rank2Cert264
import bsd.CongruentPoints272
import bsd.Rank2Cert263
import bsd.CongruentPoints271
import bsd.Rank2Cert262
import bsd.CongruentPoints270
import bsd.Rank2Cert261
import bsd.CongruentPoints269
import bsd.Rank2Cert260
import bsd.CongruentPoints268
import bsd.Rank2Cert259
import bsd.CongruentPoints267
import bsd.Rank2Cert258
import bsd.CongruentPoints266
import bsd.Rank2Cert257
import bsd.CongruentPoints265
import bsd.Rank2Cert256
import bsd.CongruentPoints264
import bsd.Rank2Cert255
import bsd.CongruentPoints263
import bsd.Rank2Cert254
import bsd.CongruentPoints262
import bsd.Rank2Cert253
import bsd.CongruentPoints261
import bsd.Rank2Cert252
import bsd.CongruentPoints260
import bsd.Rank2Cert251
import bsd.CongruentPoints259
import bsd.Rank2Cert250
import bsd.CongruentPoints258
import bsd.Rank2Cert249
import bsd.CongruentPoints257
import bsd.Rank2Cert248
import bsd.CongruentPoints256
import bsd.Rank2Cert247
import bsd.CongruentPoints255
import bsd.Rank2Cert246
import bsd.CongruentPoints254
import bsd.Rank2Cert245
import bsd.CongruentPoints253
import bsd.Rank2Cert244
import bsd.CongruentPoints252
import bsd.Rank2Cert243
import bsd.CongruentPoints251
import bsd.Rank2Cert242
import bsd.CongruentPoints250
import bsd.Rank2Cert241
import bsd.CongruentPoints249
import bsd.Rank2Cert240
import bsd.CongruentPoints248
import bsd.Rank2Cert239
import bsd.CongruentPoints247
import bsd.Rank2Cert238
import bsd.CongruentPoints246
import bsd.Rank2Cert237
import bsd.CongruentPoints245
import bsd.Rank2Cert236
import bsd.CongruentPoints244
import bsd.Rank2Cert235
import bsd.CongruentPoints243
import bsd.Rank2Cert234
import bsd.CongruentPoints242
import bsd.Rank2Cert233
import bsd.CongruentPoints241
import bsd.Rank2Cert232
import bsd.CongruentPoints240
import bsd.Rank2Cert231
import bsd.CongruentPoints239
import bsd.Rank2Cert230
import bsd.CongruentPoints238
import bsd.Rank2Cert229
import bsd.CongruentPoints237
import bsd.Rank2Cert228
import bsd.CongruentPoints236
import bsd.Rank2Cert227
import bsd.CongruentPoints235
import bsd.Rank2Cert226
import bsd.CongruentPoints234
import bsd.Rank2Cert225
import bsd.CongruentPoints233
import bsd.Rank2Cert224
import bsd.CongruentPoints232
import bsd.Rank2Cert223
import bsd.CongruentPoints231
import bsd.Rank2Cert222
import bsd.CongruentPoints230
import bsd.Rank2Cert221
import bsd.CongruentPoints229
import bsd.Rank2Cert220
import bsd.CongruentPoints228
import bsd.Rank2Cert219
import bsd.CongruentPoints227
import bsd.Rank2Cert218
import bsd.CongruentPoints226
import bsd.Rank2Cert217
import bsd.CongruentPoints225
import bsd.Rank2Cert216
import bsd.CongruentPoints224
import bsd.Rank2Cert215
import bsd.CongruentPoints223
import bsd.Rank2Cert214
import bsd.CongruentPoints222
import bsd.Rank2Cert213
import bsd.CongruentPoints221
import bsd.Rank2Cert212
import bsd.CongruentPoints220
import bsd.Rank2Cert211
import bsd.CongruentPoints219
import bsd.Rank2Cert210
import bsd.CongruentPoints218
import bsd.Rank2Cert209
import bsd.CongruentPoints217
import bsd.Rank2Cert208
import bsd.CongruentPoints216
import bsd.Rank2Cert207
import bsd.CongruentPoints215
import bsd.Rank2Cert206
import bsd.CongruentPoints214
import bsd.Rank2Cert205
import bsd.CongruentPoints213
import bsd.Rank2Cert204
import bsd.CongruentPoints212
import bsd.Rank2Cert203
import bsd.CongruentPoints211
import bsd.Rank2Cert202
import bsd.CongruentPoints210
import bsd.Rank2Cert201
import bsd.CongruentPoints209
import bsd.Rank2Cert200
import bsd.CongruentPoints208
import bsd.Rank2Cert199
import bsd.CongruentPoints207
import bsd.Rank2Cert198
import bsd.CongruentPoints206
import bsd.Rank2Cert197
import bsd.CongruentPoints205
import bsd.Rank2Cert196
import bsd.CongruentPoints204
import bsd.Rank2Cert195
import bsd.CongruentPoints203
import bsd.Rank2Cert194
import bsd.CongruentPoints202
import bsd.Rank2Cert193
import bsd.CongruentPoints201
import bsd.Rank2Cert192
import bsd.CongruentPoints200
import bsd.Rank2Cert191
import bsd.CongruentPoints199
import bsd.Rank2Cert190
import bsd.CongruentPoints198
import bsd.Rank2Cert189
import bsd.CongruentPoints197
import bsd.Rank2Cert188
import bsd.CongruentPoints196
import bsd.Rank2Cert187
import bsd.CongruentPoints195
import bsd.Rank2Cert186
import bsd.CongruentPoints194
import bsd.Rank2Cert185
import bsd.CongruentPoints193
import bsd.Rank2Cert184
import bsd.CongruentPoints192
import bsd.Rank2Cert183
import bsd.CongruentPoints191
import bsd.Rank2Cert182
import bsd.CongruentPoints190
import bsd.Rank2Cert181
import bsd.CongruentPoints189
import bsd.Rank2Cert180
import bsd.CongruentPoints188
import bsd.Rank2Cert179
import bsd.CongruentPoints187
import bsd.Rank2Cert178
import bsd.CongruentPoints186
import bsd.Rank2Cert177
import bsd.CongruentPoints185
import bsd.Rank2Cert176
import bsd.CongruentPoints184
import bsd.Rank2Cert175
import bsd.CongruentPoints183
import bsd.Rank2Cert174
import bsd.CongruentPoints182
import bsd.Rank2Cert173
import bsd.CongruentPoints181
import bsd.Rank2Cert172
import bsd.CongruentPoints180
import bsd.Rank2Cert171
import bsd.CongruentPoints179
import bsd.Rank2Cert170
import bsd.CongruentPoints178
import bsd.Rank2Cert169
import bsd.CongruentPoints177
import bsd.Rank2Cert168
import bsd.CongruentPoints176
import bsd.Rank2Cert167
import bsd.CongruentPoints175
import bsd.Rank2Cert166
import bsd.CongruentPoints174
import bsd.Rank2Cert165
import bsd.CongruentPoints173
import bsd.Rank2Cert164
import bsd.CongruentPoints172
import bsd.Rank2Cert163
import bsd.CongruentPoints171
import bsd.Rank2Cert162
import bsd.CongruentPoints170
import bsd.Rank2Cert161
import bsd.CongruentPoints169
import bsd.Rank2Cert160
import bsd.CongruentPoints168
import bsd.Rank2Cert159
import bsd.CongruentPoints167
import bsd.Rank2Cert158
import bsd.CongruentPoints166
import bsd.Rank2Cert157
import bsd.CongruentPoints165
import bsd.Rank2Cert156
import bsd.CongruentPoints164
import bsd.Rank2Cert155
import bsd.CongruentPoints163
import bsd.Rank2Cert154
import bsd.CongruentPoints162
import bsd.Rank2Cert153
import bsd.CongruentPoints161
import bsd.Rank2Cert152
import bsd.CongruentPoints160
import bsd.Rank2Cert151
import bsd.CongruentPoints159
import bsd.Rank2Cert150
import bsd.CongruentPoints158
import bsd.Rank2Cert149
import bsd.CongruentPoints157
import bsd.Rank2Cert148
import bsd.CongruentPoints156
import bsd.Rank2Cert147
import bsd.CongruentPoints155
import bsd.Rank2Cert146
import bsd.CongruentPoints154
import bsd.Rank2Cert145
import bsd.CongruentPoints153
import bsd.Rank2Cert144
import bsd.CongruentPoints152
import bsd.Rank2Cert143
import bsd.CongruentPoints151
import bsd.Rank2Cert142
import bsd.CongruentPoints150
import bsd.Rank2Cert141
import bsd.CongruentPoints149
import bsd.Rank2Cert140
import bsd.CongruentPoints148
import bsd.Rank2Cert139
import bsd.CongruentPoints147
import bsd.Rank2Cert138
import bsd.CongruentPoints146
import bsd.Rank2Cert137
import bsd.CongruentPoints145
import bsd.Rank2Cert136
import bsd.CongruentPoints144
import bsd.Rank2Cert135
import bsd.CongruentPoints143
import bsd.Rank2Cert134
import bsd.CongruentPoints142
import bsd.Rank2Cert133
import bsd.CongruentPoints141
import bsd.Rank2Cert132
import bsd.CongruentPoints140
import bsd.Rank2Cert131
import bsd.CongruentPoints139
import bsd.Rank2Cert130
import bsd.CongruentPoints138
import bsd.Rank2Cert129
import bsd.CongruentPoints137
import bsd.Rank2Cert128
import bsd.CongruentPoints136
import bsd.Rank2Cert127
import bsd.CongruentPoints135
import bsd.Rank2Cert126
import bsd.CongruentPoints134
import bsd.Rank2Cert125
import bsd.CongruentPoints133
import bsd.Rank2Cert124
import bsd.CongruentPoints132
import bsd.Rank2Cert123
import bsd.CongruentPoints131
import bsd.Rank2Cert122
import bsd.CongruentPoints130
import bsd.Rank2Cert121
import bsd.CongruentPoints129
import bsd.Rank2Cert120
import bsd.CongruentPoints128
import bsd.Rank2Cert119
import bsd.CongruentPoints127
import bsd.Rank2Cert118
import bsd.CongruentPoints126
import bsd.Rank2Cert117
import bsd.CongruentPoints125
import bsd.Rank2Cert116
import bsd.CongruentPoints124
import bsd.Rank2Cert115
import bsd.CongruentPoints123
import bsd.Rank2Cert114
import bsd.CongruentPoints122
import bsd.Rank2Cert113
import bsd.CongruentPoints121
import bsd.Rank2Cert112
import bsd.CongruentPoints120
import bsd.Rank2Cert111
import bsd.CongruentPoints119
import bsd.Rank2Cert110
import bsd.CongruentPoints118
import bsd.Rank2Cert109
import bsd.CongruentPoints117
import bsd.Rank2Cert108
import bsd.CongruentPoints116
import bsd.Rank2Cert107
import bsd.CongruentPoints115
import bsd.Rank2Cert106
import bsd.CongruentPoints114
import bsd.Rank2Cert105
import bsd.CongruentPoints113
import bsd.Rank2Cert104
import bsd.CongruentPoints112
import bsd.Rank2Cert103
import bsd.CongruentPoints111
import bsd.Rank2Cert102
import bsd.CongruentPoints110
import bsd.Rank2Cert101
import bsd.CongruentPoints109
import bsd.Rank2Cert100
import bsd.CongruentPoints108
import bsd.Rank2Cert99
import bsd.CongruentPoints107
import bsd.Rank2Cert98
import bsd.CongruentPoints106
import bsd.Rank2Cert97
import bsd.CongruentPoints105
import bsd.Rank2Cert96
import bsd.CongruentPoints104
import bsd.Rank2Cert95
import bsd.CongruentPoints103
import bsd.Rank2Cert94
import bsd.CongruentPoints102
import bsd.Rank2Cert93
import bsd.CongruentPoints101
import bsd.Rank2Cert92
import bsd.CongruentPoints100
import bsd.Rank2Cert91
import bsd.CongruentPoints99
import bsd.Rank2Cert90
import bsd.CongruentPoints98
import bsd.Rank2Cert89
import bsd.CongruentPoints97
import bsd.Rank2Cert88
import bsd.CongruentPoints96
import bsd.Rank2Cert87
import bsd.CongruentPoints95
import bsd.Rank2Cert86
import bsd.CongruentPoints94
import bsd.Rank2Cert85
import bsd.CongruentPoints93
import bsd.Rank2Cert84
import bsd.CongruentPoints92
import bsd.Rank2Cert83
import bsd.CongruentPoints91
import bsd.Rank2Cert82
import bsd.CongruentPoints90
import bsd.Rank2Cert81
import bsd.CongruentPoints89
import bsd.Rank2Cert80
import bsd.CongruentPoints88
import bsd.Rank2Cert79
import bsd.CongruentPoints87
import bsd.Rank2Cert78
import bsd.CongruentPoints86
import bsd.Rank2Cert77
import bsd.CongruentPoints85
import bsd.Rank2Cert76
import bsd.CongruentPoints84
import bsd.Rank2Cert75
import bsd.CongruentPoints83
import bsd.Rank2Cert74
import bsd.CongruentPoints82
import bsd.Rank2Cert73
import bsd.CongruentPoints81
import bsd.Rank2Cert72
import bsd.CongruentPoints80
import bsd.Rank2Cert71
import bsd.CongruentPoints79
import bsd.Rank2Cert70
import bsd.CongruentPoints78
import bsd.Rank2Cert69
import bsd.CongruentPoints77
import bsd.Rank2Cert68
import bsd.CongruentPoints76
import bsd.Rank2Cert67
import bsd.CongruentPoints75
import bsd.CongruentPoints74
import bsd.CongruentPoints73
import bsd.Rank2Cert66
import bsd.CongruentPoints72
import bsd.Rank2Cert65
import bsd.CongruentPoints71
import bsd.Rank2Cert64
import bsd.CongruentPoints70
import bsd.Rank2Cert63
import bsd.CongruentPoints69
import bsd.Rank2Cert62
import bsd.CongruentPoints68
import bsd.Rank2Cert61
import bsd.CongruentPoints67
import bsd.Rank2Cert60
import bsd.CongruentPoints66
import bsd.Rank2Cert59
import bsd.CongruentPoints65
import bsd.Rank2Cert58
import bsd.CongruentPoints64
import bsd.Rank2Cert57
import bsd.CongruentPoints63
import bsd.Rank2Cert56
import bsd.CongruentPoints62
import bsd.Rank2Cert55
import bsd.CongruentPoints61
import bsd.Rank2Cert54
import bsd.CongruentPoints60
import bsd.Rank2Cert53
import bsd.CongruentPoints59
import bsd.Rank2Cert52
import bsd.CongruentPoints58
import bsd.Rank2Cert51
import bsd.CongruentPoints57
import bsd.Rank2Cert50
import bsd.CongruentPoints56
import bsd.Rank2Cert49
import bsd.CongruentPoints55
import bsd.Rank2Cert48
import bsd.CongruentPoints54
import bsd.Rank2Cert47
import bsd.CongruentPoints53
import bsd.Rank2Cert46
import bsd.CongruentPoints52
import bsd.Rank2Cert45
import bsd.CongruentPoints51
import bsd.Rank2Cert44
import bsd.CongruentPoints50
import bsd.Rank2Cert43
import bsd.CongruentPoints49
import bsd.Rank2Cert42
import bsd.CongruentPoints48
import bsd.Rank2Cert41
import bsd.CongruentPoints47
import bsd.Rank2Cert40
import bsd.CongruentPoints46
import bsd.Rank2Cert39
import bsd.CongruentPoints45
import bsd.Rank2Cert38
import bsd.CongruentPoints44
import bsd.Rank2Cert37
import bsd.CongruentPoints43
import bsd.Rank2Cert36
import bsd.CongruentPoints42
import bsd.Rank2Cert35
import bsd.CongruentPoints41
import bsd.Rank2Cert34
import bsd.CongruentPoints40
import bsd.Rank2Cert33
import bsd.CongruentPoints39
import bsd.Rank2Cert32
import bsd.CongruentPoints38
import bsd.Rank2Cert31
import bsd.CongruentPoints37
import bsd.Rank2Cert30
import bsd.CongruentPoints36
import bsd.Rank2Cert29
import bsd.CongruentPoints35
import bsd.Rank2Cert28
import bsd.CongruentPoints34
import bsd.CongruentPoints33
import bsd.Rank2Cert27
import bsd.CongruentPoints32
import bsd.Rank2Cert26
import bsd.CongruentPoints31
import bsd.Rank2Cert25
import bsd.CongruentPoints30
import bsd.Rank2Cert24
import bsd.CongruentPoints29
import bsd.Rank2Cert23
import bsd.CongruentPoints28
import bsd.Rank2Cert22
import bsd.CongruentPoints27
import bsd.Rank2Cert21
import bsd.CongruentPoints26
import bsd.Rank2Cert20
import bsd.CongruentPoints25
import bsd.Rank2Cert19
import bsd.CongruentPoints24
import bsd.Rank2Cert18
import bsd.CongruentPoints23
import bsd.Rank2Cert17
import bsd.CongruentPoints22
import bsd.Rank2Cert16
import bsd.CongruentPoints21
import bsd.Rank2Cert15
import bsd.CongruentPoints20
import bsd.Rank2Cert14
import bsd.CongruentPoints19
import bsd.Rank2Cert13
import bsd.CongruentPoints18
import bsd.Rank2Cert12
import bsd.CongruentPoints17
import bsd.Rank2Cert11
import bsd.CongruentPoints16
import bsd.Rank2Cert10
import bsd.CongruentPoints15
import bsd.Rank2Cert9
import bsd.CongruentPoints14
import bsd.Rank2Cert8
import bsd.CongruentPoints13
import bsd.Rank2Cert7
import bsd.CongruentPoints9
import bsd.Rank2Cert3
import bsd.CongruentPoints10
import bsd.Rank2Cert4
import bsd.CongruentPoints11
import bsd.Rank2Cert5
import bsd.CongruentPoints12
import bsd.Rank2Cert6

namespace CongruentTriangle

theorem tri_of_point (X n b c : Int) (hc : c * c = X * X * X - n * n * X * (b * b * b * b)) :
    (X * X - n * n * (b * b * b * b)) * (X * X - n * n * (b * b * b * b)) + (2 * n * X * (b * b)) * (2 * n * X * (b * b))
      = (X * X + n * n * (b * b * b * b)) * (X * X + n * n * (b * b * b * b)) ∧
    (X * X - n * n * (b * b * b * b)) * (2 * n * X * (b * b)) = 2 * n * ((c * b) * (c * b)) := by
  refine ⟨by lib_int, ?_⟩
  have e : 2 * n * ((c * b) * (c * b)) = 2 * n * (b * b) * (c * c) := by lib_int
  rw [e, hc]; lib_int

/-- **Converse.** A right triangle A² + B² = C² with AB = 2nD² gives the point x = C²/(2D)², y = C(B² − A²)/(2D)³. -/
theorem point_of_tri (A B C D n : Int) (h1 : A * A + B * B = C * C) (h2 : A * B = 2 * n * (D * D)) :
    (C * (B * B - A * A)) * (C * (B * B - A * A))
      = (C * C) * (C * C) * (C * C) - n * n * (C * C) * ((2 * D) * (2 * D) * (2 * D) * (2 * D)) := by
  have e : n * n * (C * C) * ((2 * D) * (2 * D) * (2 * D) * (2 * D)) = (C * C) * ((2 * n * (D * D)) * (2 * n * (D * D))) * 4 := by
    lib_int
  have e2 : (C * (B * B - A * A)) * (C * (B * B - A * A)) = (C * C) * ((B * B - A * A) * (B * B - A * A)) := by lib_int
  rw [e, e2, ← h2, ← h1]; lib_int

def congruent (n : Nat) : Prop := ∃ A B C D : Nat, 0 < D ∧ A * A + B * B = C * C ∧ A * B = 2 * n * (D * D)

def dist (x y : Nat) : Nat := (x - y) + (y - x)

/-- the certificate of a point (x = ±a/b², y = c/b³) -/
def cert (n : Nat) (a b c : Nat) : Bool :=
  let A := dist (a * a) (n * n * (b * b * b * b)); let B := 2 * n * a * (b * b)
  let C := a * a + n * n * (b * b * b * b); let D := c * b
  Nat.blt 0 D && Nat.beq (A * A + B * B) (C * C) && Nat.beq (A * B) (2 * n * (D * D))

theorem cert_sound (n a b c : Nat) (h : cert n a b c = true) : congruent n := by
  have h' : (Nat.blt 0 (c * b) && Nat.beq (dist (a * a) (n * n * (b * b * b * b)) * dist (a * a) (n * n * (b * b * b * b))
      + 2 * n * a * (b * b) * (2 * n * a * (b * b))) ((a * a + n * n * (b * b * b * b)) * (a * a + n * n * (b * b * b * b)))
      && Nat.beq (dist (a * a) (n * n * (b * b * b * b)) * (2 * n * a * (b * b))) (2 * n * (c * b * (c * b)))) = true := h
  cases h1 : Nat.blt 0 (c * b) <;> cases h2 : Nat.beq (dist (a * a) (n * n * (b * b * b * b)) * dist (a * a) (n * n * (b * b * b * b))
      + 2 * n * a * (b * b) * (2 * n * a * (b * b))) ((a * a + n * n * (b * b * b * b)) * (a * a + n * n * (b * b * b * b))) <;>
    cases h3 : Nat.beq (dist (a * a) (n * n * (b * b * b * b)) * (2 * n * a * (b * b))) (2 * n * (c * b * (c * b))) <;>
    rw [h1, h2, h3] at h' <;> first
      | exact Bool.noConfusion h'
      | exact ⟨_, _, _, c * b, Nat.le_of_ble_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3⟩

theorem all_cert {α : Type} (f : α → Nat) (g : α → Bool) (s : ∀ x, g x = true → congruent (f x)) :
    ∀ (l : List α), l.all g = true → ∀ x, x ∈ l → congruent (f x) := by
  intro l
  induction l with
  | nil => intro _ x m; cases m
  | cons y l ih =>
    intro h x m
    have h' : (g y && l.all g) = true := h
    cases e1 : g y <;> cases e2 : l.all g <;> rw [e1, e2] at h'
    · exact Bool.noConfusion h'
    · exact Bool.noConfusion h'
    · exact Bool.noConfusion h'
    · cases m with
      | head => exact s y e1
      | tail _ m => exact ih e2 x m

def certRow (r : Nat × Bool × Nat × Nat × Nat) : Bool := cert r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
def certR2 (r : Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) : Bool := cert r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2

/-- the points of CongruentPoints (n ≤ 200), as a list -/
def pts0 : List (Nat × Bool × Nat × Nat × Nat) := [
   (101, true, 4516224269881, 63050, 9559609645758946779),
   (109, true, 297025, 42, 123384185),
   (119, true, 169, 1, 1560),
   (133, true, 1792252, 87, 1985131610),
   (134, false, 4141442, 177, 1398696488),
   (143, true, 1338649, 95, 411341268),
   (149, false, 56644, 25, 17592246),
   (151, true, 151321, 23, 49994280),
   (158, true, 2695842, 49, 4382264160),
   (159, false, 65025, 29, 29795220),
   (167, true, 118669915225, 25871, 13731952942771560),
   (181, true, 556368301801, 34950, 380821752178542701),
   (182, true, 31213, 3, 5506865),
   (183, false, 1368900, 541, 62645458590),
   (23, true, 42025, 17, 8506680),
   (29, true, 142129, 70, 1082367),
   (31, true, 1681, 7, 29520),
   (37, false, 1764, 145, 32672766),
   (38, true, 58482, 31, 11046600),
   (47, true, 16851025, 511, 47401321680),
   (53, true, 99278557225, 34034, 24583549770420915),
   (61, true, 736851025, 3198, 10643776627535),
   (62, true, 124002, 23, 42110880),
   (69, true, 1083, 1, 35568),
   (71, true, 3721, 7, 80520),
   (77, true, 216832, 53, 7114800),
   (79, true, 335952241, 161, 6157554234000),
   (86, true, 33282, 17, 4038216),
   (87, true, 525625, 77, 73251100),
   (93, true, 141267, 37, 23006340),
   (94, true, 29282, 17, 1870176),
   (95, true, 7225, 2, 613275),
   (199, true, 14207630028601, 262001, 14721540674529048360)]

theorem pts0_on : pts0.all (fun (n, s, a, b, c) => CongruentPoints5.onC n s a b c) = true := rfl
theorem cert0 : pts0.all certRow = true := rfl

theorem cert5 : CongruentPoints5.pts.all certRow = true := rfl
theorem cert6 : CongruentPoints6.pts.all certRow = true := rfl
theorem cert7 : CongruentPoints7.pts.all certRow = true := rfl
theorem cert8 : CongruentPoints8.pts.all certRow = true := rfl
theorem cert_r2b : Rank2Cert2.rows.all certR2 = true := rfl
theorem cert9 : CongruentPoints9.pts.all certRow = true := rfl
theorem cert_r2c : Rank2Cert3.rows.all certR2 = true := rfl
theorem cert10 : CongruentPoints10.pts.all certRow = true := rfl
theorem cert_r2d : Rank2Cert4.rows.all certR2 = true := rfl
theorem cert11 : CongruentPoints11.pts.all certRow = true := rfl
theorem cert_r2e : Rank2Cert5.rows.all certR2 = true := rfl
theorem cert12 : CongruentPoints12.pts.all certRow = true := rfl
theorem cert_r2f : Rank2Cert6.rows.all certR2 = true := rfl
theorem cert13 : CongruentPoints13.pts.all certRow = true := rfl
theorem cert_r2g : Rank2Cert7.rows.all certR2 = true := rfl
theorem cert14 : CongruentPoints14.pts.all certRow = true := rfl
theorem cert_r2h : Rank2Cert8.rows.all certR2 = true := rfl
theorem cert15 : CongruentPoints15.pts.all certRow = true := rfl
theorem cert_r2i : Rank2Cert9.rows.all certR2 = true := rfl
theorem cert16 : CongruentPoints16.pts.all certRow = true := rfl
theorem cert_r2j : Rank2Cert10.rows.all certR2 = true := rfl
theorem cert17 : CongruentPoints17.pts.all certRow = true := rfl
theorem cert_r2k : Rank2Cert11.rows.all certR2 = true := rfl
theorem cert18 : CongruentPoints18.pts.all certRow = true := rfl
theorem cert_r2l : Rank2Cert12.rows.all certR2 = true := rfl
theorem cert19 : CongruentPoints19.pts.all certRow = true := rfl
theorem cert_r2m : Rank2Cert13.rows.all certR2 = true := rfl
theorem cert20 : CongruentPoints20.pts.all certRow = true := rfl
theorem cert_r2n : Rank2Cert14.rows.all certR2 = true := rfl
theorem cert21 : CongruentPoints21.pts.all certRow = true := rfl
theorem cert_r2o : Rank2Cert15.rows.all certR2 = true := rfl
theorem cert22 : CongruentPoints22.pts.all certRow = true := rfl
theorem cert_r2p : Rank2Cert16.rows.all certR2 = true := rfl
theorem cert23 : CongruentPoints23.pts.all certRow = true := rfl
theorem cert_r2q : Rank2Cert17.rows.all certR2 = true := rfl
theorem cert24 : CongruentPoints24.pts.all certRow = true := rfl
theorem cert_r2r : Rank2Cert18.rows.all certR2 = true := rfl
theorem cert25 : CongruentPoints25.pts.all certRow = true := rfl
theorem cert_r2s : Rank2Cert19.rows.all certR2 = true := rfl
theorem cert26 : CongruentPoints26.pts.all certRow = true := rfl
theorem cert_r2t : Rank2Cert20.rows.all certR2 = true := rfl
theorem cert27 : CongruentPoints27.pts.all certRow = true := rfl
theorem cert_r2u : Rank2Cert21.rows.all certR2 = true := rfl
theorem cert28 : CongruentPoints28.pts.all certRow = true := rfl
theorem cert_r2v : Rank2Cert22.rows.all certR2 = true := rfl
theorem cert29 : CongruentPoints29.pts.all certRow = true := rfl
theorem cert_r2w : Rank2Cert23.rows.all certR2 = true := rfl
theorem cert30 : CongruentPoints30.pts.all certRow = true := rfl
theorem cert_r2x : Rank2Cert24.rows.all certR2 = true := rfl
theorem cert31 : CongruentPoints31.pts.all certRow = true := rfl
theorem cert_r2y : Rank2Cert25.rows.all certR2 = true := rfl
theorem cert32 : CongruentPoints32.pts.all certRow = true := rfl
theorem cert_r2z : Rank2Cert26.rows.all certR2 = true := rfl
theorem cert33 : CongruentPoints33.pts.all certRow = true := rfl
theorem cert_r2aa : Rank2Cert27.rows.all certR2 = true := rfl
set_option maxRecDepth 100000 in
theorem cert34 : CongruentPoints34.pts.all certRow = true := rfl
theorem cert35 : CongruentPoints35.pts.all certRow = true := rfl
theorem cert_r2ab : Rank2Cert28.rows.all certR2 = true := rfl
theorem cert36 : CongruentPoints36.pts.all certRow = true := rfl
theorem cert_r2ac : Rank2Cert29.rows.all certR2 = true := rfl
theorem cert37 : CongruentPoints37.pts.all certRow = true := rfl
theorem cert_r2ad : Rank2Cert30.rows.all certR2 = true := rfl
theorem cert38 : CongruentPoints38.pts.all certRow = true := rfl
theorem cert_r2ae : Rank2Cert31.rows.all certR2 = true := rfl
theorem cert39 : CongruentPoints39.pts.all certRow = true := rfl
theorem cert_r2af : Rank2Cert32.rows.all certR2 = true := rfl
theorem cert40 : CongruentPoints40.pts.all certRow = true := rfl
theorem cert_r2ag : Rank2Cert33.rows.all certR2 = true := rfl
theorem cert41 : CongruentPoints41.pts.all certRow = true := rfl
theorem cert_r2ah : Rank2Cert34.rows.all certR2 = true := rfl
theorem cert42 : CongruentPoints42.pts.all certRow = true := rfl
theorem cert_r2ai : Rank2Cert35.rows.all certR2 = true := rfl
theorem cert43 : CongruentPoints43.pts.all certRow = true := rfl
theorem cert_r2aj : Rank2Cert36.rows.all certR2 = true := rfl
theorem cert44 : CongruentPoints44.pts.all certRow = true := rfl
theorem cert_r2ak : Rank2Cert37.rows.all certR2 = true := rfl
theorem cert45 : CongruentPoints45.pts.all certRow = true := rfl
theorem cert_r2al : Rank2Cert38.rows.all certR2 = true := rfl
theorem cert46 : CongruentPoints46.pts.all certRow = true := rfl
theorem cert_r2am : Rank2Cert39.rows.all certR2 = true := rfl
theorem cert47 : CongruentPoints47.pts.all certRow = true := rfl
theorem cert_r2an : Rank2Cert40.rows.all certR2 = true := rfl
theorem cert48 : CongruentPoints48.pts.all certRow = true := rfl
theorem cert_r2ao : Rank2Cert41.rows.all certR2 = true := rfl
theorem cert49 : CongruentPoints49.pts.all certRow = true := rfl
theorem cert_r2ap : Rank2Cert42.rows.all certR2 = true := rfl
theorem cert50 : CongruentPoints50.pts.all certRow = true := rfl
theorem cert_r2aq : Rank2Cert43.rows.all certR2 = true := rfl
theorem cert51 : CongruentPoints51.pts.all certRow = true := rfl
theorem cert_r2ar : Rank2Cert44.rows.all certR2 = true := rfl
theorem cert52 : CongruentPoints52.pts.all certRow = true := rfl
theorem cert_r2as : Rank2Cert45.rows.all certR2 = true := rfl
theorem cert53 : CongruentPoints53.pts.all certRow = true := rfl
theorem cert_r2at : Rank2Cert46.rows.all certR2 = true := rfl
theorem cert54 : CongruentPoints54.pts.all certRow = true := rfl
theorem cert_r2au : Rank2Cert47.rows.all certR2 = true := rfl
theorem cert55 : CongruentPoints55.pts.all certRow = true := rfl
theorem cert_r2av : Rank2Cert48.rows.all certR2 = true := rfl
theorem cert56 : CongruentPoints56.pts.all certRow = true := rfl
theorem cert_r2aw : Rank2Cert49.rows.all certR2 = true := rfl
theorem cert57 : CongruentPoints57.pts.all certRow = true := rfl
theorem cert_r2ax : Rank2Cert50.rows.all certR2 = true := rfl
theorem cert58 : CongruentPoints58.pts.all certRow = true := rfl
theorem cert_r2ay : Rank2Cert51.rows.all certR2 = true := rfl
theorem cert59 : CongruentPoints59.pts.all certRow = true := rfl
theorem cert_r2az : Rank2Cert52.rows.all certR2 = true := rfl
theorem cert60 : CongruentPoints60.pts.all certRow = true := rfl
theorem cert_r2ba : Rank2Cert53.rows.all certR2 = true := rfl
theorem cert61 : CongruentPoints61.pts.all certRow = true := rfl
theorem cert_r2bb : Rank2Cert54.rows.all certR2 = true := rfl
theorem cert62 : CongruentPoints62.pts.all certRow = true := rfl
theorem cert_r2bc : Rank2Cert55.rows.all certR2 = true := rfl
theorem cert63 : CongruentPoints63.pts.all certRow = true := rfl
theorem cert_r2bd : Rank2Cert56.rows.all certR2 = true := rfl
theorem cert64 : CongruentPoints64.pts.all certRow = true := rfl
theorem cert_r2be : Rank2Cert57.rows.all certR2 = true := rfl
theorem cert65 : CongruentPoints65.pts.all certRow = true := rfl
theorem cert_r2bf : Rank2Cert58.rows.all certR2 = true := rfl
theorem cert66 : CongruentPoints66.pts.all certRow = true := rfl
theorem cert_r2bg : Rank2Cert59.rows.all certR2 = true := rfl
theorem cert67 : CongruentPoints67.pts.all certRow = true := rfl
theorem cert_r2bh : Rank2Cert60.rows.all certR2 = true := rfl
theorem cert68 : CongruentPoints68.pts.all certRow = true := rfl
theorem cert_r2bi : Rank2Cert61.rows.all certR2 = true := rfl
theorem cert69 : CongruentPoints69.pts.all certRow = true := rfl
theorem cert_r2bj : Rank2Cert62.rows.all certR2 = true := rfl
theorem cert70 : CongruentPoints70.pts.all certRow = true := rfl
theorem cert_r2bk : Rank2Cert63.rows.all certR2 = true := rfl
theorem cert71 : CongruentPoints71.pts.all certRow = true := rfl
theorem cert_r2bl : Rank2Cert64.rows.all certR2 = true := rfl
theorem cert72 : CongruentPoints72.pts.all certRow = true := rfl
theorem cert_r2bm : Rank2Cert65.rows.all certR2 = true := rfl
theorem cert73 : CongruentPoints73.pts.all certRow = true := rfl
theorem cert_r2bn : Rank2Cert66.rows.all certR2 = true := rfl
theorem cert74 : CongruentPoints74.pts.all certRow = true := rfl
theorem cert75 : CongruentPoints75.pts.all certRow = true := rfl
theorem cert76 : CongruentPoints76.pts.all certRow = true := rfl
theorem cert_r2bo : Rank2Cert67.rows.all certR2 = true := rfl
theorem cert77 : CongruentPoints77.pts.all certRow = true := rfl
theorem cert_r2bp : Rank2Cert68.rows.all certR2 = true := rfl
theorem cert78 : CongruentPoints78.pts.all certRow = true := rfl
theorem cert_r2bq : Rank2Cert69.rows.all certR2 = true := rfl
theorem cert79 : CongruentPoints79.pts.all certRow = true := rfl
theorem cert_r2br : Rank2Cert70.rows.all certR2 = true := rfl
theorem cert80 : CongruentPoints80.pts.all certRow = true := rfl
theorem cert_r2bs : Rank2Cert71.rows.all certR2 = true := rfl
theorem cert81 : CongruentPoints81.pts.all certRow = true := rfl
theorem cert_r2bt : Rank2Cert72.rows.all certR2 = true := rfl
theorem cert82 : CongruentPoints82.pts.all certRow = true := rfl
theorem cert_r2bu : Rank2Cert73.rows.all certR2 = true := rfl
theorem cert83 : CongruentPoints83.pts.all certRow = true := rfl
theorem cert_r2bv : Rank2Cert74.rows.all certR2 = true := rfl
theorem cert84 : CongruentPoints84.pts.all certRow = true := rfl
theorem cert_r2bw : Rank2Cert75.rows.all certR2 = true := rfl
theorem cert85 : CongruentPoints85.pts.all certRow = true := rfl
theorem cert_r2bx : Rank2Cert76.rows.all certR2 = true := rfl
theorem cert86 : CongruentPoints86.pts.all certRow = true := rfl
theorem cert_r2by : Rank2Cert77.rows.all certR2 = true := rfl
theorem cert87 : CongruentPoints87.pts.all certRow = true := rfl
theorem cert_r2bz : Rank2Cert78.rows.all certR2 = true := rfl
theorem cert88 : CongruentPoints88.pts.all certRow = true := rfl
theorem cert_r2ca : Rank2Cert79.rows.all certR2 = true := rfl
theorem cert89 : CongruentPoints89.pts.all certRow = true := rfl
theorem cert_r2cb : Rank2Cert80.rows.all certR2 = true := rfl
theorem cert90 : CongruentPoints90.pts.all certRow = true := rfl
theorem cert_r2cc : Rank2Cert81.rows.all certR2 = true := rfl
theorem cert91 : CongruentPoints91.pts.all certRow = true := rfl
theorem cert_r2cd : Rank2Cert82.rows.all certR2 = true := rfl
theorem cert92 : CongruentPoints92.pts.all certRow = true := rfl
theorem cert_r2ce : Rank2Cert83.rows.all certR2 = true := rfl
theorem cert93 : CongruentPoints93.pts.all certRow = true := rfl
theorem cert_r2cf : Rank2Cert84.rows.all certR2 = true := rfl
theorem cert94 : CongruentPoints94.pts.all certRow = true := rfl
theorem cert_r2cg : Rank2Cert85.rows.all certR2 = true := rfl
theorem cert95 : CongruentPoints95.pts.all certRow = true := rfl
theorem cert_r2ch : Rank2Cert86.rows.all certR2 = true := rfl
theorem cert96 : CongruentPoints96.pts.all certRow = true := rfl
theorem cert_r2ci : Rank2Cert87.rows.all certR2 = true := rfl
theorem cert97 : CongruentPoints97.pts.all certRow = true := rfl
theorem cert_r2cj : Rank2Cert88.rows.all certR2 = true := rfl
theorem cert98 : CongruentPoints98.pts.all certRow = true := rfl
theorem cert_r2ck : Rank2Cert89.rows.all certR2 = true := rfl
theorem cert99 : CongruentPoints99.pts.all certRow = true := rfl
theorem cert_r2cl : Rank2Cert90.rows.all certR2 = true := rfl
theorem cert100 : CongruentPoints100.pts.all certRow = true := rfl
theorem cert_r2cm : Rank2Cert91.rows.all certR2 = true := rfl
theorem cert101 : CongruentPoints101.pts.all certRow = true := rfl
theorem cert_r2cn : Rank2Cert92.rows.all certR2 = true := rfl
theorem cert102 : CongruentPoints102.pts.all certRow = true := rfl
theorem cert_r2co : Rank2Cert93.rows.all certR2 = true := rfl
theorem cert103 : CongruentPoints103.pts.all certRow = true := rfl
theorem cert_r2cp : Rank2Cert94.rows.all certR2 = true := rfl
theorem cert104 : CongruentPoints104.pts.all certRow = true := rfl
theorem cert_r2cq : Rank2Cert95.rows.all certR2 = true := rfl
theorem cert105 : CongruentPoints105.pts.all certRow = true := rfl
theorem cert_r2cr : Rank2Cert96.rows.all certR2 = true := rfl
theorem cert106 : CongruentPoints106.pts.all certRow = true := rfl
theorem cert_r2cs : Rank2Cert97.rows.all certR2 = true := rfl
theorem cert107 : CongruentPoints107.pts.all certRow = true := rfl
theorem cert_r2ct : Rank2Cert98.rows.all certR2 = true := rfl
theorem cert108 : CongruentPoints108.pts.all certRow = true := rfl
theorem cert_r2cu : Rank2Cert99.rows.all certR2 = true := rfl
theorem cert109 : CongruentPoints109.pts.all certRow = true := rfl
theorem cert_r2cv : Rank2Cert100.rows.all certR2 = true := rfl
theorem cert110 : CongruentPoints110.pts.all certRow = true := rfl
theorem cert_r2cw : Rank2Cert101.rows.all certR2 = true := rfl
theorem cert111 : CongruentPoints111.pts.all certRow = true := rfl
theorem cert_r2cx : Rank2Cert102.rows.all certR2 = true := rfl
theorem cert112 : CongruentPoints112.pts.all certRow = true := rfl
theorem cert_r2cy : Rank2Cert103.rows.all certR2 = true := rfl
theorem cert113 : CongruentPoints113.pts.all certRow = true := rfl
theorem cert_r2cz : Rank2Cert104.rows.all certR2 = true := rfl
theorem cert114 : CongruentPoints114.pts.all certRow = true := rfl
theorem cert_r2da : Rank2Cert105.rows.all certR2 = true := rfl
theorem cert115 : CongruentPoints115.pts.all certRow = true := rfl
theorem cert_r2db : Rank2Cert106.rows.all certR2 = true := rfl
theorem cert116 : CongruentPoints116.pts.all certRow = true := rfl
theorem cert_r2dc : Rank2Cert107.rows.all certR2 = true := rfl
theorem cert117 : CongruentPoints117.pts.all certRow = true := rfl
theorem cert_r2dd : Rank2Cert108.rows.all certR2 = true := rfl
theorem cert118 : CongruentPoints118.pts.all certRow = true := rfl
theorem cert_r2de : Rank2Cert109.rows.all certR2 = true := rfl
theorem cert119 : CongruentPoints119.pts.all certRow = true := rfl
theorem cert_r2df : Rank2Cert110.rows.all certR2 = true := rfl
theorem cert120 : CongruentPoints120.pts.all certRow = true := rfl
theorem cert_r2dg : Rank2Cert111.rows.all certR2 = true := rfl
theorem cert121 : CongruentPoints121.pts.all certRow = true := rfl
theorem cert_r2dh : Rank2Cert112.rows.all certR2 = true := rfl
theorem cert122 : CongruentPoints122.pts.all certRow = true := rfl
theorem cert_r2di : Rank2Cert113.rows.all certR2 = true := rfl
theorem cert123 : CongruentPoints123.pts.all certRow = true := rfl
theorem cert_r2dj : Rank2Cert114.rows.all certR2 = true := rfl
theorem cert124 : CongruentPoints124.pts.all certRow = true := rfl
theorem cert_r2dk : Rank2Cert115.rows.all certR2 = true := rfl
theorem cert125 : CongruentPoints125.pts.all certRow = true := rfl
theorem cert_r2dl : Rank2Cert116.rows.all certR2 = true := rfl
theorem cert126 : CongruentPoints126.pts.all certRow = true := rfl
theorem cert_r2dm : Rank2Cert117.rows.all certR2 = true := rfl
theorem cert127 : CongruentPoints127.pts.all certRow = true := rfl
theorem cert_r2dn : Rank2Cert118.rows.all certR2 = true := rfl
theorem cert128 : CongruentPoints128.pts.all certRow = true := rfl
theorem cert_r2do : Rank2Cert119.rows.all certR2 = true := rfl
theorem cert129 : CongruentPoints129.pts.all certRow = true := rfl
theorem cert_r2dp : Rank2Cert120.rows.all certR2 = true := rfl
theorem cert130 : CongruentPoints130.pts.all certRow = true := rfl
theorem cert_r2dq : Rank2Cert121.rows.all certR2 = true := rfl
theorem cert131 : CongruentPoints131.pts.all certRow = true := rfl
theorem cert_r2dr : Rank2Cert122.rows.all certR2 = true := rfl
theorem cert132 : CongruentPoints132.pts.all certRow = true := rfl
theorem cert_r2ds : Rank2Cert123.rows.all certR2 = true := rfl
theorem cert133 : CongruentPoints133.pts.all certRow = true := rfl
theorem cert_r2dt : Rank2Cert124.rows.all certR2 = true := rfl
theorem cert134 : CongruentPoints134.pts.all certRow = true := rfl
theorem cert_r2du : Rank2Cert125.rows.all certR2 = true := rfl
theorem cert135 : CongruentPoints135.pts.all certRow = true := rfl
theorem cert_r2dv : Rank2Cert126.rows.all certR2 = true := rfl
theorem cert136 : CongruentPoints136.pts.all certRow = true := rfl
theorem cert_r2dw : Rank2Cert127.rows.all certR2 = true := rfl
theorem cert137 : CongruentPoints137.pts.all certRow = true := rfl
theorem cert_r2dx : Rank2Cert128.rows.all certR2 = true := rfl
theorem cert138 : CongruentPoints138.pts.all certRow = true := rfl
theorem cert_r2dy : Rank2Cert129.rows.all certR2 = true := rfl
theorem cert139 : CongruentPoints139.pts.all certRow = true := rfl
theorem cert_r2dz : Rank2Cert130.rows.all certR2 = true := rfl
theorem cert140 : CongruentPoints140.pts.all certRow = true := rfl
theorem cert_r2ea : Rank2Cert131.rows.all certR2 = true := rfl
theorem cert141 : CongruentPoints141.pts.all certRow = true := rfl
theorem cert_r2eb : Rank2Cert132.rows.all certR2 = true := rfl
theorem cert142 : CongruentPoints142.pts.all certRow = true := rfl
theorem cert_r2ec : Rank2Cert133.rows.all certR2 = true := rfl
theorem cert143 : CongruentPoints143.pts.all certRow = true := rfl
theorem cert_r2ed : Rank2Cert134.rows.all certR2 = true := rfl
theorem cert144 : CongruentPoints144.pts.all certRow = true := rfl
theorem cert_r2ee : Rank2Cert135.rows.all certR2 = true := rfl
theorem cert145 : CongruentPoints145.pts.all certRow = true := rfl
theorem cert_r2ef : Rank2Cert136.rows.all certR2 = true := rfl
theorem cert146 : CongruentPoints146.pts.all certRow = true := rfl
theorem cert_r2eg : Rank2Cert137.rows.all certR2 = true := rfl
theorem cert147 : CongruentPoints147.pts.all certRow = true := rfl
theorem cert_r2eh : Rank2Cert138.rows.all certR2 = true := rfl
theorem cert148 : CongruentPoints148.pts.all certRow = true := rfl
theorem cert_r2ei : Rank2Cert139.rows.all certR2 = true := rfl
theorem cert149 : CongruentPoints149.pts.all certRow = true := rfl
theorem cert_r2ej : Rank2Cert140.rows.all certR2 = true := rfl
theorem cert150 : CongruentPoints150.pts.all certRow = true := rfl
theorem cert_r2ek : Rank2Cert141.rows.all certR2 = true := rfl
theorem cert151 : CongruentPoints151.pts.all certRow = true := rfl
theorem cert_r2el : Rank2Cert142.rows.all certR2 = true := rfl
theorem cert152 : CongruentPoints152.pts.all certRow = true := rfl
theorem cert_r2em : Rank2Cert143.rows.all certR2 = true := rfl
theorem cert153 : CongruentPoints153.pts.all certRow = true := rfl
theorem cert_r2en : Rank2Cert144.rows.all certR2 = true := rfl
theorem cert154 : CongruentPoints154.pts.all certRow = true := rfl
theorem cert_r2eo : Rank2Cert145.rows.all certR2 = true := rfl
theorem cert155 : CongruentPoints155.pts.all certRow = true := rfl
theorem cert_r2ep : Rank2Cert146.rows.all certR2 = true := rfl
theorem cert156 : CongruentPoints156.pts.all certRow = true := rfl
theorem cert_r2eq : Rank2Cert147.rows.all certR2 = true := rfl
theorem cert157 : CongruentPoints157.pts.all certRow = true := rfl
theorem cert_r2er : Rank2Cert148.rows.all certR2 = true := rfl
theorem cert158 : CongruentPoints158.pts.all certRow = true := rfl
theorem cert_r2es : Rank2Cert149.rows.all certR2 = true := rfl
theorem cert159 : CongruentPoints159.pts.all certRow = true := rfl
theorem cert_r2et : Rank2Cert150.rows.all certR2 = true := rfl
theorem cert160 : CongruentPoints160.pts.all certRow = true := rfl
theorem cert_r2eu : Rank2Cert151.rows.all certR2 = true := rfl
theorem cert161 : CongruentPoints161.pts.all certRow = true := rfl
theorem cert_r2ev : Rank2Cert152.rows.all certR2 = true := rfl
theorem cert162 : CongruentPoints162.pts.all certRow = true := rfl
theorem cert_r2ew : Rank2Cert153.rows.all certR2 = true := rfl
theorem cert163 : CongruentPoints163.pts.all certRow = true := rfl
theorem cert_r2ex : Rank2Cert154.rows.all certR2 = true := rfl
theorem cert164 : CongruentPoints164.pts.all certRow = true := rfl
theorem cert_r2ey : Rank2Cert155.rows.all certR2 = true := rfl
theorem cert165 : CongruentPoints165.pts.all certRow = true := rfl
theorem cert_r2ez : Rank2Cert156.rows.all certR2 = true := rfl
theorem cert166 : CongruentPoints166.pts.all certRow = true := rfl
theorem cert_r2fa : Rank2Cert157.rows.all certR2 = true := rfl
theorem cert167 : CongruentPoints167.pts.all certRow = true := rfl
theorem cert_r2fb : Rank2Cert158.rows.all certR2 = true := rfl
theorem cert168 : CongruentPoints168.pts.all certRow = true := rfl
theorem cert_r2fc : Rank2Cert159.rows.all certR2 = true := rfl
theorem cert169 : CongruentPoints169.pts.all certRow = true := rfl
theorem cert_r2fd : Rank2Cert160.rows.all certR2 = true := rfl
theorem cert170 : CongruentPoints170.pts.all certRow = true := rfl
theorem cert_r2fe : Rank2Cert161.rows.all certR2 = true := rfl
theorem cert171 : CongruentPoints171.pts.all certRow = true := rfl
theorem cert_r2ff : Rank2Cert162.rows.all certR2 = true := rfl
theorem cert172 : CongruentPoints172.pts.all certRow = true := rfl
theorem cert_r2fg : Rank2Cert163.rows.all certR2 = true := rfl
theorem cert173 : CongruentPoints173.pts.all certRow = true := rfl
theorem cert_r2fh : Rank2Cert164.rows.all certR2 = true := rfl
theorem cert174 : CongruentPoints174.pts.all certRow = true := rfl
theorem cert_r2fi : Rank2Cert165.rows.all certR2 = true := rfl
theorem cert175 : CongruentPoints175.pts.all certRow = true := rfl
theorem cert_r2fj : Rank2Cert166.rows.all certR2 = true := rfl
theorem cert176 : CongruentPoints176.pts.all certRow = true := rfl
theorem cert_r2fk : Rank2Cert167.rows.all certR2 = true := rfl
theorem cert177 : CongruentPoints177.pts.all certRow = true := rfl
theorem cert_r2fl : Rank2Cert168.rows.all certR2 = true := rfl
theorem cert178 : CongruentPoints178.pts.all certRow = true := rfl
theorem cert_r2fm : Rank2Cert169.rows.all certR2 = true := rfl
theorem cert179 : CongruentPoints179.pts.all certRow = true := rfl
theorem cert_r2fn : Rank2Cert170.rows.all certR2 = true := rfl
theorem cert180 : CongruentPoints180.pts.all certRow = true := rfl
theorem cert_r2fo : Rank2Cert171.rows.all certR2 = true := rfl
theorem cert181 : CongruentPoints181.pts.all certRow = true := rfl
theorem cert_r2fp : Rank2Cert172.rows.all certR2 = true := rfl
theorem cert182 : CongruentPoints182.pts.all certRow = true := rfl
theorem cert_r2fq : Rank2Cert173.rows.all certR2 = true := rfl
theorem cert183 : CongruentPoints183.pts.all certRow = true := rfl
theorem cert_r2fr : Rank2Cert174.rows.all certR2 = true := rfl
theorem cert184 : CongruentPoints184.pts.all certRow = true := rfl
theorem cert_r2fs : Rank2Cert175.rows.all certR2 = true := rfl
theorem cert185 : CongruentPoints185.pts.all certRow = true := rfl
theorem cert_r2ft : Rank2Cert176.rows.all certR2 = true := rfl
theorem cert186 : CongruentPoints186.pts.all certRow = true := rfl
theorem cert_r2fu : Rank2Cert177.rows.all certR2 = true := rfl
theorem cert187 : CongruentPoints187.pts.all certRow = true := rfl
theorem cert_r2fv : Rank2Cert178.rows.all certR2 = true := rfl
theorem cert188 : CongruentPoints188.pts.all certRow = true := rfl
theorem cert_r2fw : Rank2Cert179.rows.all certR2 = true := rfl
theorem cert189 : CongruentPoints189.pts.all certRow = true := rfl
theorem cert_r2fx : Rank2Cert180.rows.all certR2 = true := rfl
theorem cert190 : CongruentPoints190.pts.all certRow = true := rfl
theorem cert_r2fy : Rank2Cert181.rows.all certR2 = true := rfl
theorem cert191 : CongruentPoints191.pts.all certRow = true := rfl
theorem cert_r2fz : Rank2Cert182.rows.all certR2 = true := rfl
theorem cert192 : CongruentPoints192.pts.all certRow = true := rfl
theorem cert_r2ga : Rank2Cert183.rows.all certR2 = true := rfl
theorem cert193 : CongruentPoints193.pts.all certRow = true := rfl
theorem cert_r2gb : Rank2Cert184.rows.all certR2 = true := rfl
theorem cert194 : CongruentPoints194.pts.all certRow = true := rfl
theorem cert_r2gc : Rank2Cert185.rows.all certR2 = true := rfl
theorem cert195 : CongruentPoints195.pts.all certRow = true := rfl
theorem cert_r2gd : Rank2Cert186.rows.all certR2 = true := rfl
theorem cert196 : CongruentPoints196.pts.all certRow = true := rfl
theorem cert_r2ge : Rank2Cert187.rows.all certR2 = true := rfl
theorem cert197 : CongruentPoints197.pts.all certRow = true := rfl
theorem cert_r2gf : Rank2Cert188.rows.all certR2 = true := rfl
theorem cert198 : CongruentPoints198.pts.all certRow = true := rfl
theorem cert_r2gg : Rank2Cert189.rows.all certR2 = true := rfl
theorem cert199 : CongruentPoints199.pts.all certRow = true := rfl
theorem cert_r2gh : Rank2Cert190.rows.all certR2 = true := rfl
theorem cert200 : CongruentPoints200.pts.all certRow = true := rfl
theorem cert_r2gi : Rank2Cert191.rows.all certR2 = true := rfl
theorem cert201 : CongruentPoints201.pts.all certRow = true := rfl
theorem cert_r2gj : Rank2Cert192.rows.all certR2 = true := rfl
theorem cert202 : CongruentPoints202.pts.all certRow = true := rfl
theorem cert_r2gk : Rank2Cert193.rows.all certR2 = true := rfl
theorem cert203 : CongruentPoints203.pts.all certRow = true := rfl
theorem cert_r2gl : Rank2Cert194.rows.all certR2 = true := rfl
theorem cert204 : CongruentPoints204.pts.all certRow = true := rfl
theorem cert_r2gm : Rank2Cert195.rows.all certR2 = true := rfl
theorem cert205 : CongruentPoints205.pts.all certRow = true := rfl
theorem cert_r2gn : Rank2Cert196.rows.all certR2 = true := rfl
theorem cert206 : CongruentPoints206.pts.all certRow = true := rfl
theorem cert_r2go : Rank2Cert197.rows.all certR2 = true := rfl
theorem cert207 : CongruentPoints207.pts.all certRow = true := rfl
theorem cert_r2gp : Rank2Cert198.rows.all certR2 = true := rfl
theorem cert208 : CongruentPoints208.pts.all certRow = true := rfl
theorem cert_r2gq : Rank2Cert199.rows.all certR2 = true := rfl
theorem cert209 : CongruentPoints209.pts.all certRow = true := rfl
theorem cert_r2gr : Rank2Cert200.rows.all certR2 = true := rfl
theorem cert210 : CongruentPoints210.pts.all certRow = true := rfl
theorem cert_r2gs : Rank2Cert201.rows.all certR2 = true := rfl
theorem cert211 : CongruentPoints211.pts.all certRow = true := rfl
theorem cert_r2gt : Rank2Cert202.rows.all certR2 = true := rfl
theorem cert212 : CongruentPoints212.pts.all certRow = true := rfl
theorem cert_r2gu : Rank2Cert203.rows.all certR2 = true := rfl
theorem cert213 : CongruentPoints213.pts.all certRow = true := rfl
theorem cert_r2gv : Rank2Cert204.rows.all certR2 = true := rfl
theorem cert214 : CongruentPoints214.pts.all certRow = true := rfl
theorem cert_r2gw : Rank2Cert205.rows.all certR2 = true := rfl
theorem cert215 : CongruentPoints215.pts.all certRow = true := rfl
theorem cert_r2gx : Rank2Cert206.rows.all certR2 = true := rfl
theorem cert216 : CongruentPoints216.pts.all certRow = true := rfl
theorem cert_r2gy : Rank2Cert207.rows.all certR2 = true := rfl
theorem cert217 : CongruentPoints217.pts.all certRow = true := rfl
theorem cert_r2gz : Rank2Cert208.rows.all certR2 = true := rfl
theorem cert218 : CongruentPoints218.pts.all certRow = true := rfl
theorem cert_r2ha : Rank2Cert209.rows.all certR2 = true := rfl
theorem cert219 : CongruentPoints219.pts.all certRow = true := rfl
theorem cert_r2hb : Rank2Cert210.rows.all certR2 = true := rfl
theorem cert220 : CongruentPoints220.pts.all certRow = true := rfl
theorem cert_r2hc : Rank2Cert211.rows.all certR2 = true := rfl
theorem cert221 : CongruentPoints221.pts.all certRow = true := rfl
theorem cert_r2hd : Rank2Cert212.rows.all certR2 = true := rfl
theorem cert222 : CongruentPoints222.pts.all certRow = true := rfl
theorem cert_r2he : Rank2Cert213.rows.all certR2 = true := rfl
theorem cert223 : CongruentPoints223.pts.all certRow = true := rfl
theorem cert_r2hf : Rank2Cert214.rows.all certR2 = true := rfl
theorem cert224 : CongruentPoints224.pts.all certRow = true := rfl
theorem cert_r2hg : Rank2Cert215.rows.all certR2 = true := rfl
theorem cert225 : CongruentPoints225.pts.all certRow = true := rfl
theorem cert_r2hh : Rank2Cert216.rows.all certR2 = true := rfl
theorem cert226 : CongruentPoints226.pts.all certRow = true := rfl
theorem cert_r2hi : Rank2Cert217.rows.all certR2 = true := rfl
theorem cert227 : CongruentPoints227.pts.all certRow = true := rfl
theorem cert_r2hj : Rank2Cert218.rows.all certR2 = true := rfl
theorem cert228 : CongruentPoints228.pts.all certRow = true := rfl
theorem cert_r2hk : Rank2Cert219.rows.all certR2 = true := rfl
theorem cert229 : CongruentPoints229.pts.all certRow = true := rfl
theorem cert_r2hl : Rank2Cert220.rows.all certR2 = true := rfl
theorem cert230 : CongruentPoints230.pts.all certRow = true := rfl
theorem cert_r2hm : Rank2Cert221.rows.all certR2 = true := rfl
theorem cert231 : CongruentPoints231.pts.all certRow = true := rfl
theorem cert_r2hn : Rank2Cert222.rows.all certR2 = true := rfl
theorem cert232 : CongruentPoints232.pts.all certRow = true := rfl
theorem cert_r2ho : Rank2Cert223.rows.all certR2 = true := rfl
theorem cert233 : CongruentPoints233.pts.all certRow = true := rfl
theorem cert_r2hp : Rank2Cert224.rows.all certR2 = true := rfl
theorem cert234 : CongruentPoints234.pts.all certRow = true := rfl
theorem cert_r2hq : Rank2Cert225.rows.all certR2 = true := rfl
theorem cert235 : CongruentPoints235.pts.all certRow = true := rfl
theorem cert_r2hr : Rank2Cert226.rows.all certR2 = true := rfl
theorem cert236 : CongruentPoints236.pts.all certRow = true := rfl
theorem cert_r2hs : Rank2Cert227.rows.all certR2 = true := rfl
theorem cert237 : CongruentPoints237.pts.all certRow = true := rfl
theorem cert_r2ht : Rank2Cert228.rows.all certR2 = true := rfl
theorem cert238 : CongruentPoints238.pts.all certRow = true := rfl
theorem cert_r2hu : Rank2Cert229.rows.all certR2 = true := rfl
theorem cert239 : CongruentPoints239.pts.all certRow = true := rfl
theorem cert_r2hv : Rank2Cert230.rows.all certR2 = true := rfl
theorem cert240 : CongruentPoints240.pts.all certRow = true := rfl
theorem cert_r2hw : Rank2Cert231.rows.all certR2 = true := rfl
theorem cert241 : CongruentPoints241.pts.all certRow = true := rfl
theorem cert_r2hx : Rank2Cert232.rows.all certR2 = true := rfl
theorem cert242 : CongruentPoints242.pts.all certRow = true := rfl
theorem cert_r2hy : Rank2Cert233.rows.all certR2 = true := rfl
theorem cert243 : CongruentPoints243.pts.all certRow = true := rfl
theorem cert_r2hz : Rank2Cert234.rows.all certR2 = true := rfl
theorem cert244 : CongruentPoints244.pts.all certRow = true := rfl
theorem cert_r2ia : Rank2Cert235.rows.all certR2 = true := rfl
theorem cert245 : CongruentPoints245.pts.all certRow = true := rfl
theorem cert_r2ib : Rank2Cert236.rows.all certR2 = true := rfl
theorem cert246 : CongruentPoints246.pts.all certRow = true := rfl
theorem cert_r2ic : Rank2Cert237.rows.all certR2 = true := rfl
theorem cert247 : CongruentPoints247.pts.all certRow = true := rfl
theorem cert_r2id : Rank2Cert238.rows.all certR2 = true := rfl
theorem cert248 : CongruentPoints248.pts.all certRow = true := rfl
theorem cert_r2ie : Rank2Cert239.rows.all certR2 = true := rfl
theorem cert249 : CongruentPoints249.pts.all certRow = true := rfl
theorem cert_r2if : Rank2Cert240.rows.all certR2 = true := rfl
theorem cert250 : CongruentPoints250.pts.all certRow = true := rfl
theorem cert_r2ig : Rank2Cert241.rows.all certR2 = true := rfl
theorem cert251 : CongruentPoints251.pts.all certRow = true := rfl
theorem cert_r2ih : Rank2Cert242.rows.all certR2 = true := rfl
theorem cert252 : CongruentPoints252.pts.all certRow = true := rfl
theorem cert_r2ii : Rank2Cert243.rows.all certR2 = true := rfl
theorem cert253 : CongruentPoints253.pts.all certRow = true := rfl
theorem cert_r2ij : Rank2Cert244.rows.all certR2 = true := rfl
theorem cert254 : CongruentPoints254.pts.all certRow = true := rfl
theorem cert_r2ik : Rank2Cert245.rows.all certR2 = true := rfl
theorem cert255 : CongruentPoints255.pts.all certRow = true := rfl
theorem cert_r2il : Rank2Cert246.rows.all certR2 = true := rfl
theorem cert256 : CongruentPoints256.pts.all certRow = true := rfl
theorem cert_r2im : Rank2Cert247.rows.all certR2 = true := rfl
theorem cert257 : CongruentPoints257.pts.all certRow = true := rfl
theorem cert_r2in : Rank2Cert248.rows.all certR2 = true := rfl
theorem cert258 : CongruentPoints258.pts.all certRow = true := rfl
theorem cert_r2io : Rank2Cert249.rows.all certR2 = true := rfl
theorem cert259 : CongruentPoints259.pts.all certRow = true := rfl
theorem cert_r2ip : Rank2Cert250.rows.all certR2 = true := rfl
theorem cert260 : CongruentPoints260.pts.all certRow = true := rfl
theorem cert_r2iq : Rank2Cert251.rows.all certR2 = true := rfl
theorem cert261 : CongruentPoints261.pts.all certRow = true := rfl
theorem cert_r2ir : Rank2Cert252.rows.all certR2 = true := rfl
theorem cert262 : CongruentPoints262.pts.all certRow = true := rfl
theorem cert_r2is : Rank2Cert253.rows.all certR2 = true := rfl
theorem cert263 : CongruentPoints263.pts.all certRow = true := rfl
theorem cert_r2it : Rank2Cert254.rows.all certR2 = true := rfl
theorem cert264 : CongruentPoints264.pts.all certRow = true := rfl
theorem cert_r2iu : Rank2Cert255.rows.all certR2 = true := rfl
theorem cert265 : CongruentPoints265.pts.all certRow = true := rfl
theorem cert_r2iv : Rank2Cert256.rows.all certR2 = true := rfl
theorem cert266 : CongruentPoints266.pts.all certRow = true := rfl
theorem cert_r2iw : Rank2Cert257.rows.all certR2 = true := rfl
theorem cert267 : CongruentPoints267.pts.all certRow = true := rfl
theorem cert_r2ix : Rank2Cert258.rows.all certR2 = true := rfl
theorem cert268 : CongruentPoints268.pts.all certRow = true := rfl
theorem cert_r2iy : Rank2Cert259.rows.all certR2 = true := rfl
theorem cert269 : CongruentPoints269.pts.all certRow = true := rfl
theorem cert_r2iz : Rank2Cert260.rows.all certR2 = true := rfl
theorem cert270 : CongruentPoints270.pts.all certRow = true := rfl
theorem cert_r2ja : Rank2Cert261.rows.all certR2 = true := rfl
theorem cert271 : CongruentPoints271.pts.all certRow = true := rfl
theorem cert_r2jb : Rank2Cert262.rows.all certR2 = true := rfl
theorem cert272 : CongruentPoints272.pts.all certRow = true := rfl
theorem cert_r2jc : Rank2Cert263.rows.all certR2 = true := rfl
theorem cert273 : CongruentPoints273.pts.all certRow = true := rfl
theorem cert_r2jd : Rank2Cert264.rows.all certR2 = true := rfl
theorem cert274 : CongruentPoints274.pts.all certRow = true := rfl
theorem cert_r2je : Rank2Cert265.rows.all certR2 = true := rfl
theorem cert275 : CongruentPoints275.pts.all certRow = true := rfl
theorem cert_r2jf : Rank2Cert266.rows.all certR2 = true := rfl
theorem cert276 : CongruentPoints276.pts.all certRow = true := rfl
theorem cert_r2jg : Rank2Cert267.rows.all certR2 = true := rfl
theorem cert277 : CongruentPoints277.pts.all certRow = true := rfl
theorem cert_r2jh : Rank2Cert268.rows.all certR2 = true := rfl
theorem cert278 : CongruentPoints278.pts.all certRow = true := rfl
theorem cert_r2ji : Rank2Cert269.rows.all certR2 = true := rfl
theorem cert279 : CongruentPoints279.pts.all certRow = true := rfl
theorem cert_r2jj : Rank2Cert270.rows.all certR2 = true := rfl
theorem cert280 : CongruentPoints280.pts.all certRow = true := rfl
theorem cert_r2jk : Rank2Cert271.rows.all certR2 = true := rfl
theorem cert281 : CongruentPoints281.pts.all certRow = true := rfl
theorem cert_r2jl : Rank2Cert272.rows.all certR2 = true := rfl
theorem cert282 : CongruentPoints282.pts.all certRow = true := rfl
theorem cert_r2jm : Rank2Cert273.rows.all certR2 = true := rfl
theorem cert283 : CongruentPoints283.pts.all certRow = true := rfl
theorem cert_r2jn : Rank2Cert274.rows.all certR2 = true := rfl
theorem cert284 : CongruentPoints284.pts.all certRow = true := rfl
theorem cert_r2jo : Rank2Cert275.rows.all certR2 = true := rfl
theorem cert285 : CongruentPoints285.pts.all certRow = true := rfl
theorem cert_r2jp : Rank2Cert276.rows.all certR2 = true := rfl
theorem cert286 : CongruentPoints286.pts.all certRow = true := rfl
theorem cert_r2jq : Rank2Cert277.rows.all certR2 = true := rfl
theorem cert287 : CongruentPoints287.pts.all certRow = true := rfl
theorem cert_r2jr : Rank2Cert278.rows.all certR2 = true := rfl
theorem cert288 : CongruentPoints288.pts.all certRow = true := rfl
theorem cert_r2js : Rank2Cert279.rows.all certR2 = true := rfl
theorem cert289 : CongruentPoints289.pts.all certRow = true := rfl
theorem cert_r2jt : Rank2Cert280.rows.all certR2 = true := rfl
theorem cert290 : CongruentPoints290.pts.all certRow = true := rfl
theorem cert_r2ju : Rank2Cert281.rows.all certR2 = true := rfl
theorem cert291 : CongruentPoints291.pts.all certRow = true := rfl
theorem cert_r2jv : Rank2Cert282.rows.all certR2 = true := rfl
theorem cert292 : CongruentPoints292.pts.all certRow = true := rfl
theorem cert_r2jw : Rank2Cert283.rows.all certR2 = true := rfl
theorem cert293 : CongruentPoints293.pts.all certRow = true := rfl
theorem cert_r2jx : Rank2Cert284.rows.all certR2 = true := rfl
theorem cert294 : CongruentPoints294.pts.all certRow = true := rfl
theorem cert_r2jy : Rank2Cert285.rows.all certR2 = true := rfl
theorem cert295 : CongruentPoints295.pts.all certRow = true := rfl
theorem cert_r2jz : Rank2Cert286.rows.all certR2 = true := rfl
theorem cert296 : CongruentPoints296.pts.all certRow = true := rfl
theorem cert_r2ka : Rank2Cert287.rows.all certR2 = true := rfl
theorem cert297 : CongruentPoints297.pts.all certRow = true := rfl
theorem cert_r2kb : Rank2Cert288.rows.all certR2 = true := rfl
theorem cert298 : CongruentPoints298.pts.all certRow = true := rfl
theorem cert_r2kc : Rank2Cert289.rows.all certR2 = true := rfl
theorem cert299 : CongruentPoints299.pts.all certRow = true := rfl
theorem cert_r2kd : Rank2Cert290.rows.all certR2 = true := rfl
theorem cert300 : CongruentPoints300.pts.all certRow = true := rfl
theorem cert_r2ke : Rank2Cert291.rows.all certR2 = true := rfl
theorem cert301 : CongruentPoints301.pts.all certRow = true := rfl
theorem cert_r2kf : Rank2Cert292.rows.all certR2 = true := rfl
theorem cert302 : CongruentPoints302.pts.all certRow = true := rfl
theorem cert_r2kg : Rank2Cert293.rows.all certR2 = true := rfl
theorem cert303 : CongruentPoints303.pts.all certRow = true := rfl
theorem cert_r2kh : Rank2Cert294.rows.all certR2 = true := rfl
theorem cert304 : CongruentPoints304.pts.all certRow = true := rfl
theorem cert_r2ki : Rank2Cert295.rows.all certR2 = true := rfl
theorem cert305 : CongruentPoints305.pts.all certRow = true := rfl
theorem cert_r2kj : Rank2Cert296.rows.all certR2 = true := rfl
theorem cert306 : CongruentPoints306.pts.all certRow = true := rfl
theorem cert_r2kk : Rank2Cert297.rows.all certR2 = true := rfl
theorem cert307 : CongruentPoints307.pts.all certRow = true := rfl
theorem cert_r2kl : Rank2Cert298.rows.all certR2 = true := rfl
theorem cert308 : CongruentPoints308.pts.all certRow = true := rfl
theorem cert_r2km : Rank2Cert299.rows.all certR2 = true := rfl
theorem cert309 : CongruentPoints309.pts.all certRow = true := rfl
theorem cert_r2kn : Rank2Cert300.rows.all certR2 = true := rfl
theorem cert310 : CongruentPoints310.pts.all certRow = true := rfl
theorem cert_r2ko : Rank2Cert301.rows.all certR2 = true := rfl
theorem cert311 : CongruentPoints311.pts.all certRow = true := rfl
theorem cert_r2kp : Rank2Cert302.rows.all certR2 = true := rfl
theorem cert312 : CongruentPoints312.pts.all certRow = true := rfl
theorem cert_r2kq : Rank2Cert303.rows.all certR2 = true := rfl
theorem cert313 : CongruentPoints313.pts.all certRow = true := rfl
theorem cert_r2kr : Rank2Cert304.rows.all certR2 = true := rfl
theorem cert314 : CongruentPoints314.pts.all certRow = true := rfl
theorem cert_r2ks : Rank2Cert305.rows.all certR2 = true := rfl
theorem cert315 : CongruentPoints315.pts.all certRow = true := rfl
theorem cert_r2kt : Rank2Cert306.rows.all certR2 = true := rfl
theorem cert316 : CongruentPoints316.pts.all certRow = true := rfl
theorem cert_r2ku : Rank2Cert307.rows.all certR2 = true := rfl
theorem cert317 : CongruentPoints317.pts.all certRow = true := rfl
theorem cert_r2kv : Rank2Cert308.rows.all certR2 = true := rfl
theorem cert318 : CongruentPoints318.pts.all certRow = true := rfl
theorem cert_r2kw : Rank2Cert309.rows.all certR2 = true := rfl
theorem cert319 : CongruentPoints319.pts.all certRow = true := rfl
theorem cert_r2kx : Rank2Cert310.rows.all certR2 = true := rfl
theorem cert320 : CongruentPoints320.pts.all certRow = true := rfl
theorem cert_r2ky : Rank2Cert311.rows.all certR2 = true := rfl
theorem cert321 : CongruentPoints321.pts.all certRow = true := rfl
theorem cert_r2kz : Rank2Cert312.rows.all certR2 = true := rfl
theorem cert322 : CongruentPoints322.pts.all certRow = true := rfl
theorem cert_r2la : Rank2Cert313.rows.all certR2 = true := rfl
theorem cert323 : CongruentPoints323.pts.all certRow = true := rfl
theorem cert_r2lb : Rank2Cert314.rows.all certR2 = true := rfl
theorem cert324 : CongruentPoints324.pts.all certRow = true := rfl
theorem cert_r2lc : Rank2Cert315.rows.all certR2 = true := rfl
theorem cert325 : CongruentPoints325.pts.all certRow = true := rfl
theorem cert_r2ld : Rank2Cert316.rows.all certR2 = true := rfl
theorem cert326 : CongruentPoints326.pts.all certRow = true := rfl
theorem cert_r2le : Rank2Cert317.rows.all certR2 = true := rfl
theorem cert327 : CongruentPoints327.pts.all certRow = true := rfl
theorem cert_r2lf : Rank2Cert318.rows.all certR2 = true := rfl
theorem cert328 : CongruentPoints328.pts.all certRow = true := rfl
theorem cert_r2lg : Rank2Cert319.rows.all certR2 = true := rfl
theorem cert329 : CongruentPoints329.pts.all certRow = true := rfl
theorem cert_r2lh : Rank2Cert320.rows.all certR2 = true := rfl
theorem cert330 : CongruentPoints330.pts.all certRow = true := rfl
theorem cert_r2li : Rank2Cert321.rows.all certR2 = true := rfl
theorem cert331 : CongruentPoints331.pts.all certRow = true := rfl
theorem cert_r2lj : Rank2Cert322.rows.all certR2 = true := rfl
theorem cert332 : CongruentPoints332.pts.all certRow = true := rfl
theorem cert_r2lk : Rank2Cert323.rows.all certR2 = true := rfl
theorem cert333 : CongruentPoints333.pts.all certRow = true := rfl
theorem cert_r2ll : Rank2Cert324.rows.all certR2 = true := rfl
theorem cert334 : CongruentPoints334.pts.all certRow = true := rfl
theorem cert_r2lm : Rank2Cert325.rows.all certR2 = true := rfl
theorem cert335 : CongruentPoints335.pts.all certRow = true := rfl
theorem cert_r2ln : Rank2Cert326.rows.all certR2 = true := rfl
theorem cert336 : CongruentPoints336.pts.all certRow = true := rfl
theorem cert_r2lo : Rank2Cert327.rows.all certR2 = true := rfl
theorem cert337 : CongruentPoints337.pts.all certRow = true := rfl
theorem cert_r2lp : Rank2Cert328.rows.all certR2 = true := rfl
theorem cert338 : CongruentPoints338.pts.all certRow = true := rfl
theorem cert_r2lq : Rank2Cert329.rows.all certR2 = true := rfl
theorem cert339 : CongruentPoints339.pts.all certRow = true := rfl
theorem cert_r2lr : Rank2Cert330.rows.all certR2 = true := rfl
theorem cert340 : CongruentPoints340.pts.all certRow = true := rfl
theorem cert_r2ls : Rank2Cert331.rows.all certR2 = true := rfl
theorem cert341 : CongruentPoints341.pts.all certRow = true := rfl
theorem cert_r2lt : Rank2Cert332.rows.all certR2 = true := rfl
theorem cert342 : CongruentPoints342.pts.all certRow = true := rfl
theorem cert_r2lu : Rank2Cert333.rows.all certR2 = true := rfl
theorem cert343 : CongruentPoints343.pts.all certRow = true := rfl
theorem cert_r2lv : Rank2Cert334.rows.all certR2 = true := rfl
theorem cert344 : CongruentPoints344.pts.all certRow = true := rfl
theorem cert_r2lw : Rank2Cert335.rows.all certR2 = true := rfl
theorem cert345 : CongruentPoints345.pts.all certRow = true := rfl
theorem cert_r2lx : Rank2Cert336.rows.all certR2 = true := rfl
theorem cert346 : CongruentPoints346.pts.all certRow = true := rfl
theorem cert_r2ly : Rank2Cert337.rows.all certR2 = true := rfl
theorem cert347 : CongruentPoints347.pts.all certRow = true := rfl
theorem cert_r2lz : Rank2Cert338.rows.all certR2 = true := rfl
theorem cert348 : CongruentPoints348.pts.all certRow = true := rfl
theorem cert_r2ma : Rank2Cert339.rows.all certR2 = true := rfl
theorem cert349 : CongruentPoints349.pts.all certRow = true := rfl
theorem cert_r2mb : Rank2Cert340.rows.all certR2 = true := rfl
theorem cert350 : CongruentPoints350.pts.all certRow = true := rfl
theorem cert_r2mc : Rank2Cert341.rows.all certR2 = true := rfl
theorem cert351 : CongruentPoints351.pts.all certRow = true := rfl
theorem cert_r2md : Rank2Cert342.rows.all certR2 = true := rfl
theorem cert352 : CongruentPoints352.pts.all certRow = true := rfl
theorem cert_r2me : Rank2Cert343.rows.all certR2 = true := rfl
theorem cert353 : CongruentPoints353.pts.all certRow = true := rfl
theorem cert_r2mf : Rank2Cert344.rows.all certR2 = true := rfl
theorem cert354 : CongruentPoints354.pts.all certRow = true := rfl
theorem cert_r2mg : Rank2Cert345.rows.all certR2 = true := rfl
theorem cert355 : CongruentPoints355.pts.all certRow = true := rfl
theorem cert_r2mh : Rank2Cert346.rows.all certR2 = true := rfl
theorem cert356 : CongruentPoints356.pts.all certRow = true := rfl
theorem cert_r2mi : Rank2Cert347.rows.all certR2 = true := rfl
theorem cert357 : CongruentPoints357.pts.all certRow = true := rfl
theorem cert_r2mj : Rank2Cert348.rows.all certR2 = true := rfl
theorem cert358 : CongruentPoints358.pts.all certRow = true := rfl
theorem cert_r2mk : Rank2Cert349.rows.all certR2 = true := rfl
theorem cert359 : CongruentPoints359.pts.all certRow = true := rfl
theorem cert_r2ml : Rank2Cert350.rows.all certR2 = true := rfl
theorem cert360 : CongruentPoints360.pts.all certRow = true := rfl
theorem cert_r2mm : Rank2Cert351.rows.all certR2 = true := rfl
theorem cert361 : CongruentPoints361.pts.all certRow = true := rfl
theorem cert_r2mn : Rank2Cert352.rows.all certR2 = true := rfl
theorem cert362 : CongruentPoints362.pts.all certRow = true := rfl
theorem cert_r2mo : Rank2Cert353.rows.all certR2 = true := rfl
theorem cert363 : CongruentPoints363.pts.all certRow = true := rfl
theorem cert_r2mp : Rank2Cert354.rows.all certR2 = true := rfl
theorem cert364 : CongruentPoints364.pts.all certRow = true := rfl
theorem cert_r2mq : Rank2Cert355.rows.all certR2 = true := rfl
theorem cert365 : CongruentPoints365.pts.all certRow = true := rfl
theorem cert_r2mr : Rank2Cert356.rows.all certR2 = true := rfl
theorem cert366 : CongruentPoints366.pts.all certRow = true := rfl
theorem cert_r2ms : Rank2Cert357.rows.all certR2 = true := rfl
theorem cert367 : CongruentPoints367.pts.all certRow = true := rfl
theorem cert_r2mt : Rank2Cert358.rows.all certR2 = true := rfl
theorem cert368 : CongruentPoints368.pts.all certRow = true := rfl
theorem cert_r2mu : Rank2Cert359.rows.all certR2 = true := rfl
theorem cert369 : CongruentPoints369.pts.all certRow = true := rfl
theorem cert_r2mv : Rank2Cert360.rows.all certR2 = true := rfl
theorem cert370 : CongruentPoints370.pts.all certRow = true := rfl
theorem cert_r2mw : Rank2Cert361.rows.all certR2 = true := rfl
theorem cert371 : CongruentPoints371.pts.all certRow = true := rfl
theorem cert_r2mx : Rank2Cert362.rows.all certR2 = true := rfl
theorem cert372 : CongruentPoints372.pts.all certRow = true := rfl
theorem cert_r2my : Rank2Cert363.rows.all certR2 = true := rfl
theorem cert373 : CongruentPoints373.pts.all certRow = true := rfl
theorem cert_r2mz : Rank2Cert364.rows.all certR2 = true := rfl
theorem cert374 : CongruentPoints374.pts.all certRow = true := rfl
theorem cert_r2na : Rank2Cert365.rows.all certR2 = true := rfl
theorem cert375 : CongruentPoints375.pts.all certRow = true := rfl
theorem cert_r2nb : Rank2Cert366.rows.all certR2 = true := rfl
theorem cert376 : CongruentPoints376.pts.all certRow = true := rfl
theorem cert_r2nc : Rank2Cert367.rows.all certR2 = true := rfl
theorem cert377 : CongruentPoints377.pts.all certRow = true := rfl
theorem cert_r2nd : Rank2Cert368.rows.all certR2 = true := rfl
theorem cert378 : CongruentPoints378.pts.all certRow = true := rfl
theorem cert_r2ne : Rank2Cert369.rows.all certR2 = true := rfl
theorem cert379 : CongruentPoints379.pts.all certRow = true := rfl
theorem cert_r2nf : Rank2Cert370.rows.all certR2 = true := rfl
theorem cert380 : CongruentPoints380.pts.all certRow = true := rfl
theorem cert_r2ng : Rank2Cert371.rows.all certR2 = true := rfl
theorem cert381 : CongruentPoints381.pts.all certRow = true := rfl
theorem cert_r2nh : Rank2Cert372.rows.all certR2 = true := rfl
theorem cert382 : CongruentPoints382.pts.all certRow = true := rfl
theorem cert_r2ni : Rank2Cert373.rows.all certR2 = true := rfl
theorem cert383 : CongruentPoints383.pts.all certRow = true := rfl
theorem cert_r2nj : Rank2Cert374.rows.all certR2 = true := rfl
theorem cert384 : CongruentPoints384.pts.all certRow = true := rfl
theorem cert_r2nk : Rank2Cert375.rows.all certR2 = true := rfl
theorem cert385 : CongruentPoints385.pts.all certRow = true := rfl
theorem cert_r2nl : Rank2Cert376.rows.all certR2 = true := rfl
theorem cert386 : CongruentPoints386.pts.all certRow = true := rfl
theorem cert_r2nm : Rank2Cert377.rows.all certR2 = true := rfl
theorem cert387 : CongruentPoints387.pts.all certRow = true := rfl
theorem cert_r2nn : Rank2Cert378.rows.all certR2 = true := rfl
theorem cert388 : CongruentPoints388.pts.all certRow = true := rfl
theorem cert_r2no : Rank2Cert379.rows.all certR2 = true := rfl
theorem cert389 : CongruentPoints389.pts.all certRow = true := rfl
theorem cert_r2np : Rank2Cert380.rows.all certR2 = true := rfl
theorem cert390 : CongruentPoints390.pts.all certRow = true := rfl
theorem cert_r2nq : Rank2Cert381.rows.all certR2 = true := rfl
theorem cert391 : CongruentPoints391.pts.all certRow = true := rfl
theorem cert_r2nr : Rank2Cert382.rows.all certR2 = true := rfl
theorem cert392 : CongruentPoints392.pts.all certRow = true := rfl
theorem cert_r2ns : Rank2Cert383.rows.all certR2 = true := rfl
theorem cert393 : CongruentPoints393.pts.all certRow = true := rfl
theorem cert_r2nt : Rank2Cert384.rows.all certR2 = true := rfl
theorem cert394 : CongruentPoints394.pts.all certRow = true := rfl
theorem cert_r2nu : Rank2Cert385.rows.all certR2 = true := rfl
theorem cert395 : CongruentPoints395.pts.all certRow = true := rfl
theorem cert_r2nv : Rank2Cert386.rows.all certR2 = true := rfl
theorem cert396 : CongruentPoints396.pts.all certRow = true := rfl
theorem cert_r2nw : Rank2Cert387.rows.all certR2 = true := rfl
theorem cert397 : CongruentPoints397.pts.all certRow = true := rfl
theorem cert_r2nx : Rank2Cert388.rows.all certR2 = true := rfl
theorem cert398 : CongruentPoints398.pts.all certRow = true := rfl
theorem cert_r2ny : Rank2Cert389.rows.all certR2 = true := rfl
theorem cert399 : CongruentPoints399.pts.all certRow = true := rfl
theorem cert_r2nz : Rank2Cert390.rows.all certR2 = true := rfl
theorem cert400 : CongruentPoints400.pts.all certRow = true := rfl
theorem cert_r2oa : Rank2Cert391.rows.all certR2 = true := rfl
theorem cert401 : CongruentPoints401.pts.all certRow = true := rfl
theorem cert_r2ob : Rank2Cert392.rows.all certR2 = true := rfl
theorem cert402 : CongruentPoints402.pts.all certRow = true := rfl
theorem cert_r2oc : Rank2Cert393.rows.all certR2 = true := rfl
theorem cert403 : CongruentPoints403.pts.all certRow = true := rfl
theorem cert_r2od : Rank2Cert394.rows.all certR2 = true := rfl
theorem cert404 : CongruentPoints404.pts.all certRow = true := rfl
theorem cert_r2oe : Rank2Cert395.rows.all certR2 = true := rfl
theorem cert405 : CongruentPoints405.pts.all certRow = true := rfl
theorem cert_r2of : Rank2Cert396.rows.all certR2 = true := rfl
theorem cert406 : CongruentPoints406.pts.all certRow = true := rfl
theorem cert_r2og : Rank2Cert397.rows.all certR2 = true := rfl
theorem cert407 : CongruentPoints407.pts.all certRow = true := rfl
theorem cert_r2oh : Rank2Cert398.rows.all certR2 = true := rfl
theorem cert408 : CongruentPoints408.pts.all certRow = true := rfl
theorem cert_r2oi : Rank2Cert399.rows.all certR2 = true := rfl
theorem cert409 : CongruentPoints409.pts.all certRow = true := rfl
theorem cert_r2oj : Rank2Cert400.rows.all certR2 = true := rfl
theorem cert410 : CongruentPoints410.pts.all certRow = true := rfl
theorem cert_r2ok : Rank2Cert401.rows.all certR2 = true := rfl
theorem cert411 : CongruentPoints411.pts.all certRow = true := rfl
theorem cert_r2ol : Rank2Cert402.rows.all certR2 = true := rfl
theorem cert412 : CongruentPoints412.pts.all certRow = true := rfl
theorem cert_r2om : Rank2Cert403.rows.all certR2 = true := rfl
theorem cert413 : CongruentPoints413.pts.all certRow = true := rfl
theorem cert_r2on : Rank2Cert404.rows.all certR2 = true := rfl
theorem cert414 : CongruentPoints414.pts.all certRow = true := rfl
theorem cert_r2oo : Rank2Cert405.rows.all certR2 = true := rfl
theorem cert415 : CongruentPoints415.pts.all certRow = true := rfl
theorem cert_r2op : Rank2Cert406.rows.all certR2 = true := rfl
theorem cert416 : CongruentPoints416.pts.all certRow = true := rfl
theorem cert_r2oq : Rank2Cert407.rows.all certR2 = true := rfl
theorem cert417 : CongruentPoints417.pts.all certRow = true := rfl
theorem cert_r2or : Rank2Cert408.rows.all certR2 = true := rfl
theorem cert418 : CongruentPoints418.pts.all certRow = true := rfl
theorem cert_r2os : Rank2Cert409.rows.all certR2 = true := rfl
theorem cert419 : CongruentPoints419.pts.all certRow = true := rfl
theorem cert_r2ot : Rank2Cert410.rows.all certR2 = true := rfl
theorem cert420 : CongruentPoints420.pts.all certRow = true := rfl
theorem cert_r2ou : Rank2Cert411.rows.all certR2 = true := rfl
theorem cert421 : CongruentPoints421.pts.all certRow = true := rfl
theorem cert_r2ov : Rank2Cert412.rows.all certR2 = true := rfl
theorem cert422 : CongruentPoints422.pts.all certRow = true := rfl
theorem cert_r2ow : Rank2Cert413.rows.all certR2 = true := rfl
theorem cert423 : CongruentPoints423.pts.all certRow = true := rfl
theorem cert_r2ox : Rank2Cert414.rows.all certR2 = true := rfl
theorem cert424 : CongruentPoints424.pts.all certRow = true := rfl
theorem cert_r2oy : Rank2Cert415.rows.all certR2 = true := rfl
theorem cert425 : CongruentPoints425.pts.all certRow = true := rfl
theorem cert_r2oz : Rank2Cert416.rows.all certR2 = true := rfl
theorem cert426 : CongruentPoints426.pts.all certRow = true := rfl
theorem cert_r2pa : Rank2Cert417.rows.all certR2 = true := rfl
theorem cert427 : CongruentPoints427.pts.all certRow = true := rfl
theorem cert_r2pb : Rank2Cert418.rows.all certR2 = true := rfl
theorem cert428 : CongruentPoints428.pts.all certRow = true := rfl
theorem cert_r2pc : Rank2Cert419.rows.all certR2 = true := rfl
theorem cert429 : CongruentPoints429.pts.all certRow = true := rfl
theorem cert_r2pd : Rank2Cert420.rows.all certR2 = true := rfl
theorem cert430 : CongruentPoints430.pts.all certRow = true := rfl
theorem cert_r2pe : Rank2Cert421.rows.all certR2 = true := rfl
theorem cert431 : CongruentPoints431.pts.all certRow = true := rfl
theorem cert_r2pf : Rank2Cert422.rows.all certR2 = true := rfl
theorem cert432 : CongruentPoints432.pts.all certRow = true := rfl
theorem cert_r2pg : Rank2Cert423.rows.all certR2 = true := rfl
theorem cert433 : CongruentPoints433.pts.all certRow = true := rfl
theorem cert_r2ph : Rank2Cert424.rows.all certR2 = true := rfl
theorem cert434 : CongruentPoints434.pts.all certRow = true := rfl
theorem cert_r2pi : Rank2Cert425.rows.all certR2 = true := rfl
theorem cert435 : CongruentPoints435.pts.all certRow = true := rfl
theorem cert_r2pj : Rank2Cert426.rows.all certR2 = true := rfl
theorem cert436 : CongruentPoints436.pts.all certRow = true := rfl
theorem cert_r2pk : Rank2Cert427.rows.all certR2 = true := rfl
theorem cert437 : CongruentPoints437.pts.all certRow = true := rfl
theorem cert_r2pl : Rank2Cert428.rows.all certR2 = true := rfl
theorem cert438 : CongruentPoints438.pts.all certRow = true := rfl
theorem cert_r2pm : Rank2Cert429.rows.all certR2 = true := rfl
theorem cert439 : CongruentPoints439.pts.all certRow = true := rfl
theorem cert_r2pn : Rank2Cert430.rows.all certR2 = true := rfl
theorem cert440 : CongruentPoints440.pts.all certRow = true := rfl
theorem cert_r2po : Rank2Cert431.rows.all certR2 = true := rfl
theorem cert441 : CongruentPoints441.pts.all certRow = true := rfl
theorem cert_r2pp : Rank2Cert432.rows.all certR2 = true := rfl
theorem cert442 : CongruentPoints442.pts.all certRow = true := rfl
theorem cert_r2pq : Rank2Cert433.rows.all certR2 = true := rfl
theorem cert443 : CongruentPoints443.pts.all certRow = true := rfl
theorem cert_r2pr : Rank2Cert434.rows.all certR2 = true := rfl
theorem cert444 : CongruentPoints444.pts.all certRow = true := rfl
theorem cert_r2ps : Rank2Cert435.rows.all certR2 = true := rfl
theorem cert445 : CongruentPoints445.pts.all certRow = true := rfl
theorem cert_r2pt : Rank2Cert436.rows.all certR2 = true := rfl
theorem cert446 : CongruentPoints446.pts.all certRow = true := rfl
theorem cert_r2pu : Rank2Cert437.rows.all certR2 = true := rfl
theorem cert447 : CongruentPoints447.pts.all certRow = true := rfl
theorem cert_r2pv : Rank2Cert438.rows.all certR2 = true := rfl
theorem cert448 : CongruentPoints448.pts.all certRow = true := rfl
theorem cert_r2pw : Rank2Cert439.rows.all certR2 = true := rfl
theorem cert449 : CongruentPoints449.pts.all certRow = true := rfl
theorem cert_r2px : Rank2Cert440.rows.all certR2 = true := rfl
theorem cert450 : CongruentPoints450.pts.all certRow = true := rfl
theorem cert_r2py : Rank2Cert441.rows.all certR2 = true := rfl
theorem cert451 : CongruentPoints451.pts.all certRow = true := rfl
theorem cert_r2pz : Rank2Cert442.rows.all certR2 = true := rfl
theorem cert452 : CongruentPoints452.pts.all certRow = true := rfl
theorem cert_r2qa : Rank2Cert443.rows.all certR2 = true := rfl
theorem cert453 : CongruentPoints453.pts.all certRow = true := rfl
theorem cert_r2qb : Rank2Cert444.rows.all certR2 = true := rfl
theorem cert454 : CongruentPoints454.pts.all certRow = true := rfl
theorem cert_r2qc : Rank2Cert445.rows.all certR2 = true := rfl
theorem cert455 : CongruentPoints455.pts.all certRow = true := rfl
theorem cert_r2qd : Rank2Cert446.rows.all certR2 = true := rfl
theorem cert456 : CongruentPoints456.pts.all certRow = true := rfl
theorem cert_r2qe : Rank2Cert447.rows.all certR2 = true := rfl
theorem cert457 : CongruentPoints457.pts.all certRow = true := rfl
theorem cert_r2qf : Rank2Cert448.rows.all certR2 = true := rfl
theorem cert458 : CongruentPoints458.pts.all certRow = true := rfl
theorem cert_r2qg : Rank2Cert449.rows.all certR2 = true := rfl
theorem cert459 : CongruentPoints459.pts.all certRow = true := rfl
theorem cert_r2qh : Rank2Cert450.rows.all certR2 = true := rfl
theorem cert460 : CongruentPoints460.pts.all certRow = true := rfl
theorem cert_r2qi : Rank2Cert451.rows.all certR2 = true := rfl
theorem cert461 : CongruentPoints461.pts.all certRow = true := rfl
theorem cert_r2qj : Rank2Cert452.rows.all certR2 = true := rfl
theorem cert462 : CongruentPoints462.pts.all certRow = true := rfl
theorem cert_r2qk : Rank2Cert453.rows.all certR2 = true := rfl
theorem cert463 : CongruentPoints463.pts.all certRow = true := rfl
theorem cert_r2ql : Rank2Cert454.rows.all certR2 = true := rfl
theorem cert464 : CongruentPoints464.pts.all certRow = true := rfl
theorem cert_r2qm : Rank2Cert455.rows.all certR2 = true := rfl
theorem cert465 : CongruentPoints465.pts.all certRow = true := rfl
theorem cert_r2qn : Rank2Cert456.rows.all certR2 = true := rfl
theorem cert466 : CongruentPoints466.pts.all certRow = true := rfl
theorem cert_r2qo : Rank2Cert457.rows.all certR2 = true := rfl
theorem cert467 : CongruentPoints467.pts.all certRow = true := rfl
theorem cert_r2qp : Rank2Cert458.rows.all certR2 = true := rfl
theorem cert468 : CongruentPoints468.pts.all certRow = true := rfl
theorem cert_r2qq : Rank2Cert459.rows.all certR2 = true := rfl
theorem cert469 : CongruentPoints469.pts.all certRow = true := rfl
theorem cert_r2qr : Rank2Cert460.rows.all certR2 = true := rfl
theorem cert470 : CongruentPoints470.pts.all certRow = true := rfl
theorem cert_r2qs : Rank2Cert461.rows.all certR2 = true := rfl
theorem cert471 : CongruentPoints471.pts.all certRow = true := rfl
theorem cert_r2qt : Rank2Cert462.rows.all certR2 = true := rfl
theorem cert472 : CongruentPoints472.pts.all certRow = true := rfl
theorem cert_r2qu : Rank2Cert463.rows.all certR2 = true := rfl
theorem cert473 : CongruentPoints473.pts.all certRow = true := rfl
theorem cert_r2qv : Rank2Cert464.rows.all certR2 = true := rfl
theorem cert474 : CongruentPoints474.pts.all certRow = true := rfl
theorem cert_r2qw : Rank2Cert465.rows.all certR2 = true := rfl
theorem cert475 : CongruentPoints475.pts.all certRow = true := rfl
theorem cert_r2qx : Rank2Cert466.rows.all certR2 = true := rfl
theorem cert476 : CongruentPoints476.pts.all certRow = true := rfl
theorem cert_r2qy : Rank2Cert467.rows.all certR2 = true := rfl
theorem cert477 : CongruentPoints477.pts.all certRow = true := rfl
theorem cert_r2qz : Rank2Cert468.rows.all certR2 = true := rfl
theorem cert478 : CongruentPoints478.pts.all certRow = true := rfl
theorem cert_r2ra : Rank2Cert469.rows.all certR2 = true := rfl
theorem cert479 : CongruentPoints479.pts.all certRow = true := rfl
theorem cert_r2rb : Rank2Cert470.rows.all certR2 = true := rfl
theorem cert480 : CongruentPoints480.pts.all certRow = true := rfl
theorem cert_r2rc : Rank2Cert471.rows.all certR2 = true := rfl
theorem cert481 : CongruentPoints481.pts.all certRow = true := rfl
theorem cert_r2rd : Rank2Cert472.rows.all certR2 = true := rfl
theorem cert482 : CongruentPoints482.pts.all certRow = true := rfl
theorem cert_r2re : Rank2Cert473.rows.all certR2 = true := rfl
theorem cert483 : CongruentPoints483.pts.all certRow = true := rfl
theorem cert_r2rf : Rank2Cert474.rows.all certR2 = true := rfl
theorem cert484 : CongruentPoints484.pts.all certRow = true := rfl
theorem cert_r2rg : Rank2Cert475.rows.all certR2 = true := rfl
theorem cert485 : CongruentPoints485.pts.all certRow = true := rfl
theorem cert_r2rh : Rank2Cert476.rows.all certR2 = true := rfl
theorem cert486 : CongruentPoints486.pts.all certRow = true := rfl
theorem cert_r2ri : Rank2Cert477.rows.all certR2 = true := rfl
theorem cert487 : CongruentPoints487.pts.all certRow = true := rfl
theorem cert_r2rj : Rank2Cert478.rows.all certR2 = true := rfl
theorem cert488 : CongruentPoints488.pts.all certRow = true := rfl
theorem cert_r2rk : Rank2Cert479.rows.all certR2 = true := rfl
theorem cert489 : CongruentPoints489.pts.all certRow = true := rfl
theorem cert_r2rl : Rank2Cert480.rows.all certR2 = true := rfl
theorem cert490 : CongruentPoints490.pts.all certRow = true := rfl
theorem cert_r2rm : Rank2Cert481.rows.all certR2 = true := rfl
theorem cert491 : CongruentPoints491.pts.all certRow = true := rfl
theorem cert_r2rn : Rank2Cert482.rows.all certR2 = true := rfl
theorem cert492 : CongruentPoints492.pts.all certRow = true := rfl
theorem cert_r2ro : Rank2Cert483.rows.all certR2 = true := rfl
theorem cert493 : CongruentPoints493.pts.all certRow = true := rfl
theorem cert_r2rp : Rank2Cert484.rows.all certR2 = true := rfl
theorem cert494 : CongruentPoints494.pts.all certRow = true := rfl
theorem cert_r2rq : Rank2Cert485.rows.all certR2 = true := rfl
theorem cert495 : CongruentPoints495.pts.all certRow = true := rfl
theorem cert_r2rr : Rank2Cert486.rows.all certR2 = true := rfl
theorem cert496 : CongruentPoints496.pts.all certRow = true := rfl
theorem cert_r2rs : Rank2Cert487.rows.all certR2 = true := rfl
theorem cert497 : CongruentPoints497.pts.all certRow = true := rfl
theorem cert_r2rt : Rank2Cert488.rows.all certR2 = true := rfl
theorem cert498 : CongruentPoints498.pts.all certRow = true := rfl
theorem cert_r2ru : Rank2Cert489.rows.all certR2 = true := rfl
theorem cert499 : CongruentPoints499.pts.all certRow = true := rfl
theorem cert_r2rv : Rank2Cert490.rows.all certR2 = true := rfl
theorem cert500 : CongruentPoints500.pts.all certRow = true := rfl
theorem cert_r2rw : Rank2Cert491.rows.all certR2 = true := rfl
theorem cert501 : CongruentPoints501.pts.all certRow = true := rfl
theorem cert_r2rx : Rank2Cert492.rows.all certR2 = true := rfl
theorem cert502 : CongruentPoints502.pts.all certRow = true := rfl
theorem cert_r2ry : Rank2Cert493.rows.all certR2 = true := rfl
theorem cert503 : CongruentPoints503.pts.all certRow = true := rfl
theorem cert_r2rz : Rank2Cert494.rows.all certR2 = true := rfl
theorem cert504 : CongruentPoints504.pts.all certRow = true := rfl
theorem cert_r2sa : Rank2Cert495.rows.all certR2 = true := rfl
theorem cert505 : CongruentPoints505.pts.all certRow = true := rfl
theorem cert_r2sb : Rank2Cert496.rows.all certR2 = true := rfl
theorem cert506 : CongruentPoints506.pts.all certRow = true := rfl
theorem cert_r2sc : Rank2Cert497.rows.all certR2 = true := rfl
theorem cert507 : CongruentPoints507.pts.all certRow = true := rfl
theorem cert_r2sd : Rank2Cert498.rows.all certR2 = true := rfl
theorem cert508 : CongruentPoints508.pts.all certRow = true := rfl
theorem cert_r2se : Rank2Cert499.rows.all certR2 = true := rfl
theorem cert509 : CongruentPoints509.pts.all certRow = true := rfl
theorem cert_r2sf : Rank2Cert500.rows.all certR2 = true := rfl
theorem cert510 : CongruentPoints510.pts.all certRow = true := rfl
theorem cert_r2sg : Rank2Cert501.rows.all certR2 = true := rfl
theorem cert511 : CongruentPoints511.pts.all certRow = true := rfl
theorem cert_r2sh : Rank2Cert502.rows.all certR2 = true := rfl
theorem cert512 : CongruentPoints512.pts.all certRow = true := rfl
theorem cert_r2si : Rank2Cert503.rows.all certR2 = true := rfl
theorem cert513 : CongruentPoints513.pts.all certRow = true := rfl
theorem cert_r2sj : Rank2Cert504.rows.all certR2 = true := rfl
theorem cert514 : CongruentPoints514.pts.all certRow = true := rfl
theorem cert_r2sk : Rank2Cert505.rows.all certR2 = true := rfl
theorem cert515 : CongruentPoints515.pts.all certRow = true := rfl
theorem cert_r2sl : Rank2Cert506.rows.all certR2 = true := rfl
theorem cert516 : CongruentPoints516.pts.all certRow = true := rfl
theorem cert_r2sm : Rank2Cert507.rows.all certR2 = true := rfl
theorem cert517 : CongruentPoints517.pts.all certRow = true := rfl
theorem cert_r2sn : Rank2Cert508.rows.all certR2 = true := rfl
theorem cert518 : CongruentPoints518.pts.all certRow = true := rfl
theorem cert_r2so : Rank2Cert509.rows.all certR2 = true := rfl
theorem cert519 : CongruentPoints519.pts.all certRow = true := rfl
theorem cert_r2sp : Rank2Cert510.rows.all certR2 = true := rfl
theorem cert520 : CongruentPoints520.pts.all certRow = true := rfl
theorem cert_r2sq : Rank2Cert511.rows.all certR2 = true := rfl
theorem cert521 : CongruentPoints521.pts.all certRow = true := rfl
theorem cert_r2sr : Rank2Cert512.rows.all certR2 = true := rfl
theorem cert522 : CongruentPoints522.pts.all certRow = true := rfl
theorem cert_r2ss : Rank2Cert513.rows.all certR2 = true := rfl
theorem cert523 : CongruentPoints523.pts.all certRow = true := rfl
theorem cert_r2st : Rank2Cert514.rows.all certR2 = true := rfl
theorem cert524 : CongruentPoints524.pts.all certRow = true := rfl
theorem cert_r2su : Rank2Cert515.rows.all certR2 = true := rfl
theorem cert525 : CongruentPoints525.pts.all certRow = true := rfl
theorem cert_r2sv : Rank2Cert516.rows.all certR2 = true := rfl
theorem cert526 : CongruentPoints526.pts.all certRow = true := rfl
theorem cert_r2sw : Rank2Cert517.rows.all certR2 = true := rfl
theorem cert527 : CongruentPoints527.pts.all certRow = true := rfl
theorem cert_r2sx : Rank2Cert518.rows.all certR2 = true := rfl
theorem cert528 : CongruentPoints528.pts.all certRow = true := rfl
theorem cert_r2sy : Rank2Cert519.rows.all certR2 = true := rfl
theorem cert529 : CongruentPoints529.pts.all certRow = true := rfl
theorem cert_r2sz : Rank2Cert520.rows.all certR2 = true := rfl
theorem cert530 : CongruentPoints530.pts.all certRow = true := rfl
theorem cert_r2ta : Rank2Cert521.rows.all certR2 = true := rfl
theorem cert531 : CongruentPoints531.pts.all certRow = true := rfl
theorem cert_r2tb : Rank2Cert522.rows.all certR2 = true := rfl
theorem cert532 : CongruentPoints532.pts.all certRow = true := rfl
theorem cert_r2tc : Rank2Cert523.rows.all certR2 = true := rfl
theorem cert533 : CongruentPoints533.pts.all certRow = true := rfl
theorem cert_r2td : Rank2Cert524.rows.all certR2 = true := rfl
theorem cert534 : CongruentPoints534.pts.all certRow = true := rfl
theorem cert_r2te : Rank2Cert525.rows.all certR2 = true := rfl
theorem cert535 : CongruentPoints535.pts.all certRow = true := rfl
theorem cert_r2tf : Rank2Cert526.rows.all certR2 = true := rfl
theorem cert536 : CongruentPoints536.pts.all certRow = true := rfl
theorem cert_r2tg : Rank2Cert527.rows.all certR2 = true := rfl
theorem cert537 : CongruentPoints537.pts.all certRow = true := rfl
theorem cert_r2th : Rank2Cert528.rows.all certR2 = true := rfl
theorem cert538 : CongruentPoints538.pts.all certRow = true := rfl
theorem cert_r2ti : Rank2Cert529.rows.all certR2 = true := rfl
theorem cert539 : CongruentPoints539.pts.all certRow = true := rfl
theorem cert_r2tj : Rank2Cert530.rows.all certR2 = true := rfl
theorem cert540 : CongruentPoints540.pts.all certRow = true := rfl
theorem cert_r2tk : Rank2Cert531.rows.all certR2 = true := rfl
theorem cert541 : CongruentPoints541.pts.all certRow = true := rfl
theorem cert_r2tl : Rank2Cert532.rows.all certR2 = true := rfl
theorem cert542 : CongruentPoints542.pts.all certRow = true := rfl
theorem cert_r2tm : Rank2Cert533.rows.all certR2 = true := rfl
theorem cert543 : CongruentPoints543.pts.all certRow = true := rfl
theorem cert_r2tn : Rank2Cert534.rows.all certR2 = true := rfl
theorem cert544 : CongruentPoints544.pts.all certRow = true := rfl
theorem cert_r2to : Rank2Cert535.rows.all certR2 = true := rfl
theorem cert545 : CongruentPoints545.pts.all certRow = true := rfl
theorem cert_r2tp : Rank2Cert536.rows.all certR2 = true := rfl
theorem cert546 : CongruentPoints546.pts.all certRow = true := rfl
theorem cert_r2tq : Rank2Cert537.rows.all certR2 = true := rfl
theorem cert547 : CongruentPoints547.pts.all certRow = true := rfl
theorem cert_r2tr : Rank2Cert538.rows.all certR2 = true := rfl
theorem cert548 : CongruentPoints548.pts.all certRow = true := rfl
theorem cert_r2ts : Rank2Cert539.rows.all certR2 = true := rfl
theorem cert549 : CongruentPoints549.pts.all certRow = true := rfl
theorem cert_r2tt : Rank2Cert540.rows.all certR2 = true := rfl
theorem cert550 : CongruentPoints550.pts.all certRow = true := rfl
theorem cert_r2tu : Rank2Cert541.rows.all certR2 = true := rfl
theorem cert551 : CongruentPoints551.pts.all certRow = true := rfl
theorem cert_r2tv : Rank2Cert542.rows.all certR2 = true := rfl
theorem cert552 : CongruentPoints552.pts.all certRow = true := rfl
theorem cert_r2tw : Rank2Cert543.rows.all certR2 = true := rfl
theorem cert553 : CongruentPoints553.pts.all certRow = true := rfl
theorem cert_r2tx : Rank2Cert544.rows.all certR2 = true := rfl
theorem cert554 : CongruentPoints554.pts.all certRow = true := rfl
theorem cert_r2ty : Rank2Cert545.rows.all certR2 = true := rfl
theorem cert555 : CongruentPoints555.pts.all certRow = true := rfl
theorem cert_r2tz : Rank2Cert546.rows.all certR2 = true := rfl
theorem cert556 : CongruentPoints556.pts.all certRow = true := rfl
theorem cert_r2ua : Rank2Cert547.rows.all certR2 = true := rfl
theorem cert557 : CongruentPoints557.pts.all certRow = true := rfl
theorem cert_r2ub : Rank2Cert548.rows.all certR2 = true := rfl
theorem cert558 : CongruentPoints558.pts.all certRow = true := rfl
theorem cert_r2uc : Rank2Cert549.rows.all certR2 = true := rfl
theorem cert559 : CongruentPoints559.pts.all certRow = true := rfl
theorem cert_r2ud : Rank2Cert550.rows.all certR2 = true := rfl
theorem cert560 : CongruentPoints560.pts.all certRow = true := rfl
theorem cert_r2ue : Rank2Cert551.rows.all certR2 = true := rfl
theorem cert561 : CongruentPoints561.pts.all certRow = true := rfl
theorem cert_r2uf : Rank2Cert552.rows.all certR2 = true := rfl
theorem cert562 : CongruentPoints562.pts.all certRow = true := rfl
theorem cert_r2ug : Rank2Cert553.rows.all certR2 = true := rfl
theorem cert563 : CongruentPoints563.pts.all certRow = true := rfl
theorem cert_r2uh : Rank2Cert554.rows.all certR2 = true := rfl
theorem cert564 : CongruentPoints564.pts.all certRow = true := rfl
theorem cert_r2ui : Rank2Cert555.rows.all certR2 = true := rfl
theorem cert565 : CongruentPoints565.pts.all certRow = true := rfl
theorem cert_r2uj : Rank2Cert556.rows.all certR2 = true := rfl
theorem cert566 : CongruentPoints566.pts.all certRow = true := rfl
theorem cert_r2uk : Rank2Cert557.rows.all certR2 = true := rfl
theorem cert567 : CongruentPoints567.pts.all certRow = true := rfl
theorem cert_r2ul : Rank2Cert558.rows.all certR2 = true := rfl
theorem cert568 : CongruentPoints568.pts.all certRow = true := rfl
theorem cert_r2um : Rank2Cert559.rows.all certR2 = true := rfl
theorem cert569 : CongruentPoints569.pts.all certRow = true := rfl
theorem cert_r2un : Rank2Cert560.rows.all certR2 = true := rfl
theorem cert570 : CongruentPoints570.pts.all certRow = true := rfl
theorem cert_r2uo : Rank2Cert561.rows.all certR2 = true := rfl
theorem cert571 : CongruentPoints571.pts.all certRow = true := rfl
theorem cert_r2up : Rank2Cert562.rows.all certR2 = true := rfl
theorem cert572 : CongruentPoints572.pts.all certRow = true := rfl
theorem cert_r2uq : Rank2Cert563.rows.all certR2 = true := rfl
theorem cert573 : CongruentPoints573.pts.all certRow = true := rfl
theorem cert_r2ur : Rank2Cert564.rows.all certR2 = true := rfl
theorem cert574 : CongruentPoints574.pts.all certRow = true := rfl
theorem cert_r2us : Rank2Cert565.rows.all certR2 = true := rfl
theorem cert575 : CongruentPoints575.pts.all certRow = true := rfl
theorem cert_r2ut : Rank2Cert566.rows.all certR2 = true := rfl
theorem cert576 : CongruentPoints576.pts.all certRow = true := rfl
theorem cert_r2uu : Rank2Cert567.rows.all certR2 = true := rfl
theorem cert577 : CongruentPoints577.pts.all certRow = true := rfl
theorem cert_r2uv : Rank2Cert568.rows.all certR2 = true := rfl
theorem cert578 : CongruentPoints578.pts.all certRow = true := rfl
theorem cert_r2uw : Rank2Cert569.rows.all certR2 = true := rfl
theorem cert579 : CongruentPoints579.pts.all certRow = true := rfl
theorem cert_r2ux : Rank2Cert570.rows.all certR2 = true := rfl
theorem cert580 : CongruentPoints580.pts.all certRow = true := rfl
theorem cert_r2uy : Rank2Cert571.rows.all certR2 = true := rfl
theorem cert581 : CongruentPoints581.pts.all certRow = true := rfl
theorem cert_r2uz : Rank2Cert572.rows.all certR2 = true := rfl
theorem cert582 : CongruentPoints582.pts.all certRow = true := rfl
theorem cert_r2va : Rank2Cert573.rows.all certR2 = true := rfl
theorem cert583 : CongruentPoints583.pts.all certRow = true := rfl
theorem cert_r2vb : Rank2Cert574.rows.all certR2 = true := rfl
theorem cert584 : CongruentPoints584.pts.all certRow = true := rfl
theorem cert_r2vc : Rank2Cert575.rows.all certR2 = true := rfl
theorem cert585 : CongruentPoints585.pts.all certRow = true := rfl
theorem cert_r2vd : Rank2Cert576.rows.all certR2 = true := rfl
theorem cert586 : CongruentPoints586.pts.all certRow = true := rfl
theorem cert_r2ve : Rank2Cert577.rows.all certR2 = true := rfl
theorem cert587 : CongruentPoints587.pts.all certRow = true := rfl
theorem cert_r2vf : Rank2Cert578.rows.all certR2 = true := rfl
theorem cert588 : CongruentPoints588.pts.all certRow = true := rfl
theorem cert_r2vg : Rank2Cert579.rows.all certR2 = true := rfl
theorem cert589 : CongruentPoints589.pts.all certRow = true := rfl
theorem cert_r2vh : Rank2Cert580.rows.all certR2 = true := rfl
theorem cert590 : CongruentPoints590.pts.all certRow = true := rfl
theorem cert_r2vi : Rank2Cert581.rows.all certR2 = true := rfl
theorem cert591 : CongruentPoints591.pts.all certRow = true := rfl
theorem cert_r2vj : Rank2Cert582.rows.all certR2 = true := rfl
theorem cert592 : CongruentPoints592.pts.all certRow = true := rfl
theorem cert_r2vk : Rank2Cert583.rows.all certR2 = true := rfl
theorem cert593 : CongruentPoints593.pts.all certRow = true := rfl
theorem cert_r2vl : Rank2Cert584.rows.all certR2 = true := rfl
theorem cert594 : CongruentPoints594.pts.all certRow = true := rfl
theorem cert_r2vm : Rank2Cert585.rows.all certR2 = true := rfl
theorem cert595 : CongruentPoints595.pts.all certRow = true := rfl
theorem cert_r2vn : Rank2Cert586.rows.all certR2 = true := rfl
theorem cert596 : CongruentPoints596.pts.all certRow = true := rfl
theorem cert_r2vo : Rank2Cert587.rows.all certR2 = true := rfl
theorem cert597 : CongruentPoints597.pts.all certRow = true := rfl
theorem cert_r2vp : Rank2Cert588.rows.all certR2 = true := rfl
theorem cert598 : CongruentPoints598.pts.all certRow = true := rfl
theorem cert_r2vq : Rank2Cert589.rows.all certR2 = true := rfl
theorem cert599 : CongruentPoints599.pts.all certRow = true := rfl
theorem cert_r2vr : Rank2Cert590.rows.all certR2 = true := rfl
theorem cert600 : CongruentPoints600.pts.all certRow = true := rfl
theorem cert_r2vs : Rank2Cert591.rows.all certR2 = true := rfl
theorem cert601 : CongruentPoints601.pts.all certRow = true := rfl
theorem cert_r2vt : Rank2Cert592.rows.all certR2 = true := rfl
theorem cert602 : CongruentPoints602.pts.all certRow = true := rfl
theorem cert_r2vu : Rank2Cert593.rows.all certR2 = true := rfl
theorem cert603 : CongruentPoints603.pts.all certRow = true := rfl
theorem cert_r2vv : Rank2Cert594.rows.all certR2 = true := rfl
theorem cert604 : CongruentPoints604.pts.all certRow = true := rfl
theorem cert_r2vw : Rank2Cert595.rows.all certR2 = true := rfl
theorem cert605 : CongruentPoints605.pts.all certRow = true := rfl
theorem cert_r2vx : Rank2Cert596.rows.all certR2 = true := rfl
theorem cert606 : CongruentPoints606.pts.all certRow = true := rfl
theorem cert_r2vy : Rank2Cert597.rows.all certR2 = true := rfl
theorem cert607 : CongruentPoints607.pts.all certRow = true := rfl
theorem cert_r2vz : Rank2Cert598.rows.all certR2 = true := rfl
theorem cert608 : CongruentPoints608.pts.all certRow = true := rfl
theorem cert_r2wa : Rank2Cert599.rows.all certR2 = true := rfl
theorem cert609 : CongruentPoints609.pts.all certRow = true := rfl
theorem cert_r2wb : Rank2Cert600.rows.all certR2 = true := rfl
theorem cert610 : CongruentPoints610.pts.all certRow = true := rfl
theorem cert_r2wc : Rank2Cert601.rows.all certR2 = true := rfl
theorem cert611 : CongruentPoints611.pts.all certRow = true := rfl
theorem cert_r2wd : Rank2Cert602.rows.all certR2 = true := rfl
theorem cert612 : CongruentPoints612.pts.all certRow = true := rfl
theorem cert_r2we : Rank2Cert603.rows.all certR2 = true := rfl
theorem cert613 : CongruentPoints613.pts.all certRow = true := rfl
theorem cert_r2wf : Rank2Cert604.rows.all certR2 = true := rfl
theorem cert614 : CongruentPoints614.pts.all certRow = true := rfl
theorem cert_r2wg : Rank2Cert605.rows.all certR2 = true := rfl
theorem cert615 : CongruentPoints615.pts.all certRow = true := rfl
theorem cert_r2wh : Rank2Cert606.rows.all certR2 = true := rfl
theorem cert616 : CongruentPoints616.pts.all certRow = true := rfl
theorem cert_r2wi : Rank2Cert607.rows.all certR2 = true := rfl
theorem cert617 : CongruentPoints617.pts.all certRow = true := rfl
theorem cert_r2wj : Rank2Cert608.rows.all certR2 = true := rfl
theorem cert618 : CongruentPoints618.pts.all certRow = true := rfl
theorem cert_r2wk : Rank2Cert609.rows.all certR2 = true := rfl
theorem cert619 : CongruentPoints619.pts.all certRow = true := rfl
theorem cert_r2wl : Rank2Cert610.rows.all certR2 = true := rfl
theorem cert620 : CongruentPoints620.pts.all certRow = true := rfl
theorem cert_r2wm : Rank2Cert611.rows.all certR2 = true := rfl
theorem cert621 : CongruentPoints621.pts.all certRow = true := rfl
theorem cert_r2wn : Rank2Cert612.rows.all certR2 = true := rfl
theorem cert622 : CongruentPoints622.pts.all certRow = true := rfl
theorem cert_r2wo : Rank2Cert613.rows.all certR2 = true := rfl
theorem cert623 : CongruentPoints623.pts.all certRow = true := rfl
theorem cert_r2wp : Rank2Cert614.rows.all certR2 = true := rfl
theorem cert624 : CongruentPoints624.pts.all certRow = true := rfl
theorem cert_r2wq : Rank2Cert615.rows.all certR2 = true := rfl
theorem cert625 : CongruentPoints625.pts.all certRow = true := rfl
theorem cert_r2wr : Rank2Cert616.rows.all certR2 = true := rfl
theorem cert626 : CongruentPoints626.pts.all certRow = true := rfl
theorem cert_r2ws : Rank2Cert617.rows.all certR2 = true := rfl
theorem cert627 : CongruentPoints627.pts.all certRow = true := rfl
theorem cert_r2wt : Rank2Cert618.rows.all certR2 = true := rfl
theorem cert628 : CongruentPoints628.pts.all certRow = true := rfl
theorem cert_r2wu : Rank2Cert619.rows.all certR2 = true := rfl
theorem cert629 : CongruentPoints629.pts.all certRow = true := rfl
theorem cert_r2wv : Rank2Cert620.rows.all certR2 = true := rfl
theorem cert630 : CongruentPoints630.pts.all certRow = true := rfl
theorem cert_r2ww : Rank2Cert621.rows.all certR2 = true := rfl
theorem cert631 : CongruentPoints631.pts.all certRow = true := rfl
theorem cert_r2wx : Rank2Cert622.rows.all certR2 = true := rfl
theorem cert632 : CongruentPoints632.pts.all certRow = true := rfl
theorem cert_r2wy : Rank2Cert623.rows.all certR2 = true := rfl
theorem cert633 : CongruentPoints633.pts.all certRow = true := rfl
theorem cert_r2wz : Rank2Cert624.rows.all certR2 = true := rfl
theorem cert634 : CongruentPoints634.pts.all certRow = true := rfl
theorem cert_r2xa : Rank2Cert625.rows.all certR2 = true := rfl
theorem cert635 : CongruentPoints635.pts.all certRow = true := rfl
theorem cert_r2xb : Rank2Cert626.rows.all certR2 = true := rfl
theorem cert636 : CongruentPoints636.pts.all certRow = true := rfl
theorem cert_r2xc : Rank2Cert627.rows.all certR2 = true := rfl
theorem cert637 : CongruentPoints637.pts.all certRow = true := rfl
theorem cert_r2xd : Rank2Cert628.rows.all certR2 = true := rfl
theorem cert638 : CongruentPoints638.pts.all certRow = true := rfl
theorem cert_r2xe : Rank2Cert629.rows.all certR2 = true := rfl
theorem cert639 : CongruentPoints639.pts.all certRow = true := rfl
theorem cert_r2xf : Rank2Cert630.rows.all certR2 = true := rfl
theorem cert640 : CongruentPoints640.pts.all certRow = true := rfl
theorem cert_r2xg : Rank2Cert631.rows.all certR2 = true := rfl
theorem cert641 : CongruentPoints641.pts.all certRow = true := rfl
theorem cert_r2xh : Rank2Cert632.rows.all certR2 = true := rfl
theorem cert642 : CongruentPoints642.pts.all certRow = true := rfl
theorem cert_r2xi : Rank2Cert633.rows.all certR2 = true := rfl
theorem cert643 : CongruentPoints643.pts.all certRow = true := rfl
theorem cert_r2xj : Rank2Cert634.rows.all certR2 = true := rfl
theorem cert644 : CongruentPoints644.pts.all certRow = true := rfl
theorem cert_r2xk : Rank2Cert635.rows.all certR2 = true := rfl
theorem cert645 : CongruentPoints645.pts.all certRow = true := rfl
theorem cert_r2xl : Rank2Cert636.rows.all certR2 = true := rfl
theorem cert646 : CongruentPoints646.pts.all certRow = true := rfl
theorem cert_r2xm : Rank2Cert637.rows.all certR2 = true := rfl
theorem cert647 : CongruentPoints647.pts.all certRow = true := rfl
theorem cert_r2xn : Rank2Cert638.rows.all certR2 = true := rfl
theorem cert648 : CongruentPoints648.pts.all certRow = true := rfl
theorem cert_r2xo : Rank2Cert639.rows.all certR2 = true := rfl
theorem cert649 : CongruentPoints649.pts.all certRow = true := rfl
theorem cert_r2xp : Rank2Cert640.rows.all certR2 = true := rfl
theorem cert650 : CongruentPoints650.pts.all certRow = true := rfl
theorem cert_r2xq : Rank2Cert641.rows.all certR2 = true := rfl
theorem cert651 : CongruentPoints651.pts.all certRow = true := rfl
theorem cert_r2xr : Rank2Cert642.rows.all certR2 = true := rfl
theorem cert652 : CongruentPoints652.pts.all certRow = true := rfl
theorem cert_r2xs : Rank2Cert643.rows.all certR2 = true := rfl
theorem cert653 : CongruentPoints653.pts.all certRow = true := rfl
theorem cert_r2xt : Rank2Cert644.rows.all certR2 = true := rfl
theorem cert654 : CongruentPoints654.pts.all certRow = true := rfl
theorem cert_r2xu : Rank2Cert645.rows.all certR2 = true := rfl
theorem cert655 : CongruentPoints655.pts.all certRow = true := rfl
theorem cert_r2xv : Rank2Cert646.rows.all certR2 = true := rfl
theorem cert656 : CongruentPoints656.pts.all certRow = true := rfl
theorem cert_r2xw : Rank2Cert647.rows.all certR2 = true := rfl
theorem cert657 : CongruentPoints657.pts.all certRow = true := rfl
theorem cert_r2xx : Rank2Cert648.rows.all certR2 = true := rfl
theorem cert658 : CongruentPoints658.pts.all certRow = true := rfl
theorem cert_r2xy : Rank2Cert649.rows.all certR2 = true := rfl
theorem cert659 : CongruentPoints659.pts.all certRow = true := rfl
theorem cert_r2xz : Rank2Cert650.rows.all certR2 = true := rfl
theorem cert660 : CongruentPoints660.pts.all certRow = true := rfl
theorem cert_r2ya : Rank2Cert651.rows.all certR2 = true := rfl
theorem cert661 : CongruentPoints661.pts.all certRow = true := rfl
theorem cert_r2yb : Rank2Cert652.rows.all certR2 = true := rfl
theorem cert662 : CongruentPoints662.pts.all certRow = true := rfl
theorem cert_r2yc : Rank2Cert653.rows.all certR2 = true := rfl
theorem cert663 : CongruentPoints663.pts.all certRow = true := rfl
theorem cert_r2yd : Rank2Cert654.rows.all certR2 = true := rfl
theorem cert664 : CongruentPoints664.pts.all certRow = true := rfl
theorem cert_r2ye : Rank2Cert655.rows.all certR2 = true := rfl
theorem cert665 : CongruentPoints665.pts.all certRow = true := rfl
theorem cert_r2yf : Rank2Cert656.rows.all certR2 = true := rfl
theorem cert666 : CongruentPoints666.pts.all certRow = true := rfl
theorem cert_r2yg : Rank2Cert657.rows.all certR2 = true := rfl
theorem cert667 : CongruentPoints667.pts.all certRow = true := rfl
theorem cert_r2yh : Rank2Cert658.rows.all certR2 = true := rfl
theorem cert668 : CongruentPoints668.pts.all certRow = true := rfl
theorem cert_r2yi : Rank2Cert659.rows.all certR2 = true := rfl
theorem cert669 : CongruentPoints669.pts.all certRow = true := rfl
theorem cert_r2yj : Rank2Cert660.rows.all certR2 = true := rfl
theorem cert670 : CongruentPoints670.pts.all certRow = true := rfl
theorem cert_r2yk : Rank2Cert661.rows.all certR2 = true := rfl
theorem cert671 : CongruentPoints671.pts.all certRow = true := rfl
theorem cert_r2yl : Rank2Cert662.rows.all certR2 = true := rfl
theorem cert672 : CongruentPoints672.pts.all certRow = true := rfl
theorem cert_r2ym : Rank2Cert663.rows.all certR2 = true := rfl
theorem cert673 : CongruentPoints673.pts.all certRow = true := rfl
theorem cert_r2yn : Rank2Cert664.rows.all certR2 = true := rfl
theorem cert674 : CongruentPoints674.pts.all certRow = true := rfl
theorem cert_r2yo : Rank2Cert665.rows.all certR2 = true := rfl
theorem cert675 : CongruentPoints675.pts.all certRow = true := rfl
theorem cert_r2yp : Rank2Cert666.rows.all certR2 = true := rfl
theorem cert676 : CongruentPoints676.pts.all certRow = true := rfl
theorem cert_r2yq : Rank2Cert667.rows.all certR2 = true := rfl
theorem cert677 : CongruentPoints677.pts.all certRow = true := rfl
theorem cert_r2yr : Rank2Cert668.rows.all certR2 = true := rfl
theorem cert678 : CongruentPoints678.pts.all certRow = true := rfl
theorem cert_r2ys : Rank2Cert669.rows.all certR2 = true := rfl
theorem cert679 : CongruentPoints679.pts.all certRow = true := rfl
theorem cert_r2yt : Rank2Cert670.rows.all certR2 = true := rfl
theorem cert680 : CongruentPoints680.pts.all certRow = true := rfl
theorem cert_r2yu : Rank2Cert671.rows.all certR2 = true := rfl
theorem cert681 : CongruentPoints681.pts.all certRow = true := rfl
theorem cert_r2yv : Rank2Cert672.rows.all certR2 = true := rfl
theorem cert682 : CongruentPoints682.pts.all certRow = true := rfl
theorem cert_r2yw : Rank2Cert673.rows.all certR2 = true := rfl
theorem cert683 : CongruentPoints683.pts.all certRow = true := rfl
theorem cert_r2yx : Rank2Cert674.rows.all certR2 = true := rfl
theorem cert684 : CongruentPoints684.pts.all certRow = true := rfl
theorem cert_r2yy : Rank2Cert675.rows.all certR2 = true := rfl
theorem cert685 : CongruentPoints685.pts.all certRow = true := rfl
theorem cert_r2yz : Rank2Cert676.rows.all certR2 = true := rfl
theorem cert686 : CongruentPoints686.pts.all certRow = true := rfl
theorem cert_r2za : Rank2Cert677.rows.all certR2 = true := rfl
theorem cert687 : CongruentPoints687.pts.all certRow = true := rfl
theorem cert_r2zb : Rank2Cert678.rows.all certR2 = true := rfl
theorem cert688 : CongruentPoints688.pts.all certRow = true := rfl
theorem cert_r2zc : Rank2Cert679.rows.all certR2 = true := rfl
theorem cert689 : CongruentPoints689.pts.all certRow = true := rfl
theorem cert_r2zd : Rank2Cert680.rows.all certR2 = true := rfl
theorem cert690 : CongruentPoints690.pts.all certRow = true := rfl
theorem cert_r2ze : Rank2Cert681.rows.all certR2 = true := rfl
theorem cert691 : CongruentPoints691.pts.all certRow = true := rfl
theorem cert_r2zf : Rank2Cert682.rows.all certR2 = true := rfl
theorem cert692 : CongruentPoints692.pts.all certRow = true := rfl
theorem cert_r2zg : Rank2Cert683.rows.all certR2 = true := rfl
theorem cert693 : CongruentPoints693.pts.all certRow = true := rfl
theorem cert_r2zh : Rank2Cert684.rows.all certR2 = true := rfl
theorem cert694 : CongruentPoints694.pts.all certRow = true := rfl
theorem cert_r2zi : Rank2Cert685.rows.all certR2 = true := rfl
theorem cert695 : CongruentPoints695.pts.all certRow = true := rfl
theorem cert_r2zj : Rank2Cert686.rows.all certR2 = true := rfl
theorem cert696 : CongruentPoints696.pts.all certRow = true := rfl
theorem cert_r2zk : Rank2Cert687.rows.all certR2 = true := rfl
theorem cert697 : CongruentPoints697.pts.all certRow = true := rfl
theorem cert_r2zl : Rank2Cert688.rows.all certR2 = true := rfl
theorem cert698 : CongruentPoints698.pts.all certRow = true := rfl
theorem cert_r2zm : Rank2Cert689.rows.all certR2 = true := rfl
theorem cert699 : CongruentPoints699.pts.all certRow = true := rfl
theorem cert_r2zn : Rank2Cert690.rows.all certR2 = true := rfl
theorem cert700 : CongruentPoints700.pts.all certRow = true := rfl
theorem cert_r2zo : Rank2Cert691.rows.all certR2 = true := rfl
theorem cert701 : CongruentPoints701.pts.all certRow = true := rfl
theorem cert_r2zp : Rank2Cert692.rows.all certR2 = true := rfl
theorem cert702 : CongruentPoints702.pts.all certRow = true := rfl
theorem cert_r2zq : Rank2Cert693.rows.all certR2 = true := rfl
theorem cert703 : CongruentPoints703.pts.all certRow = true := rfl
theorem cert_r2zr : Rank2Cert694.rows.all certR2 = true := rfl
theorem cert704 : CongruentPoints704.pts.all certRow = true := rfl
theorem cert_r2zs : Rank2Cert695.rows.all certR2 = true := rfl
theorem cert705 : CongruentPoints705.pts.all certRow = true := rfl
theorem cert_r2zt : Rank2Cert696.rows.all certR2 = true := rfl
theorem cert706 : CongruentPoints706.pts.all certRow = true := rfl
theorem cert_r2zu : Rank2Cert697.rows.all certR2 = true := rfl
theorem cert707 : CongruentPoints707.pts.all certRow = true := rfl
theorem cert_r2zv : Rank2Cert698.rows.all certR2 = true := rfl
theorem cert708 : CongruentPoints708.pts.all certRow = true := rfl
theorem cert_r2zw : Rank2Cert699.rows.all certR2 = true := rfl
theorem cert709 : CongruentPoints709.pts.all certRow = true := rfl
theorem cert_r2zx : Rank2Cert700.rows.all certR2 = true := rfl
theorem cert710 : CongruentPoints710.pts.all certRow = true := rfl
theorem cert_r2zy : Rank2Cert701.rows.all certR2 = true := rfl
theorem cert711 : CongruentPoints711.pts.all certRow = true := rfl
theorem cert_r2zz : Rank2Cert702.rows.all certR2 = true := rfl
theorem cert712 : CongruentPoints712.pts.all certRow = true := rfl
theorem cert_r2zza : Rank2Cert703.rows.all certR2 = true := rfl
theorem cert713 : CongruentPoints713.pts.all certRow = true := rfl
theorem cert_r2zzb : Rank2Cert704.rows.all certR2 = true := rfl
theorem cert714 : CongruentPoints714.pts.all certRow = true := rfl
theorem cert_r2zzc : Rank2Cert705.rows.all certR2 = true := rfl
theorem cert715 : CongruentPoints715.pts.all certRow = true := rfl
theorem cert_r2zzd : Rank2Cert706.rows.all certR2 = true := rfl
theorem cert716 : CongruentPoints716.pts.all certRow = true := rfl
theorem cert_r2zze : Rank2Cert707.rows.all certR2 = true := rfl
theorem cert717 : CongruentPoints717.pts.all certRow = true := rfl
theorem cert_r2zzf : Rank2Cert708.rows.all certR2 = true := rfl
theorem cert718 : CongruentPoints718.pts.all certRow = true := rfl
theorem cert_r2zzg : Rank2Cert709.rows.all certR2 = true := rfl
theorem cert719 : CongruentPoints719.pts.all certRow = true := rfl
theorem cert_r2zzh : Rank2Cert710.rows.all certR2 = true := rfl
theorem cert720 : CongruentPoints720.pts.all certRow = true := rfl
theorem cert_r2zzi : Rank2Cert711.rows.all certR2 = true := rfl
theorem cert721 : CongruentPoints721.pts.all certRow = true := rfl
theorem cert_r2zzj : Rank2Cert712.rows.all certR2 = true := rfl
theorem cert722 : CongruentPoints722.pts.all certRow = true := rfl
theorem cert_r2zzk : Rank2Cert713.rows.all certR2 = true := rfl
theorem cert723 : CongruentPoints723.pts.all certRow = true := rfl
theorem cert_r2zzl : Rank2Cert714.rows.all certR2 = true := rfl
theorem cert724 : CongruentPoints724.pts.all certRow = true := rfl
theorem cert_r2zzm : Rank2Cert715.rows.all certR2 = true := rfl
theorem cert725 : CongruentPoints725.pts.all certRow = true := rfl
theorem cert_r2zzn : Rank2Cert716.rows.all certR2 = true := rfl
theorem cert726 : CongruentPoints726.pts.all certRow = true := rfl
theorem cert_r2zzo : Rank2Cert717.rows.all certR2 = true := rfl
theorem cert727 : CongruentPoints727.pts.all certRow = true := rfl
theorem cert_r2zzp : Rank2Cert718.rows.all certR2 = true := rfl
theorem cert728 : CongruentPoints728.pts.all certRow = true := rfl
theorem cert_r2zzq : Rank2Cert719.rows.all certR2 = true := rfl
theorem cert729 : CongruentPoints729.pts.all certRow = true := rfl
theorem cert_r2zzr : Rank2Cert720.rows.all certR2 = true := rfl
theorem cert730 : CongruentPoints730.pts.all certRow = true := rfl
theorem cert_r2zzs : Rank2Cert721.rows.all certR2 = true := rfl
theorem cert731 : CongruentPoints731.pts.all certRow = true := rfl
theorem cert_r2zzt : Rank2Cert722.rows.all certR2 = true := rfl
theorem cert732 : CongruentPoints732.pts.all certRow = true := rfl
theorem cert_r2zzu : Rank2Cert723.rows.all certR2 = true := rfl
theorem cert733 : CongruentPoints733.pts.all certRow = true := rfl
theorem cert_r2zzv : Rank2Cert724.rows.all certR2 = true := rfl
theorem cert734 : CongruentPoints734.pts.all certRow = true := rfl
theorem cert_r2zzw : Rank2Cert725.rows.all certR2 = true := rfl
theorem cert735 : CongruentPoints735.pts.all certRow = true := rfl
theorem cert_r2zzx : Rank2Cert726.rows.all certR2 = true := rfl
theorem cert736 : CongruentPoints736.pts.all certRow = true := rfl
theorem cert_r2zzy : Rank2Cert727.rows.all certR2 = true := rfl
theorem cert737 : CongruentPoints737.pts.all certRow = true := rfl
theorem cert_r2zzz : Rank2Cert728.rows.all certR2 = true := rfl
theorem cert738 : CongruentPoints738.pts.all certRow = true := rfl
theorem cert_r2zzza : Rank2Cert729.rows.all certR2 = true := rfl
theorem cert739 : CongruentPoints739.pts.all certRow = true := rfl
theorem cert_r2zzzb : Rank2Cert730.rows.all certR2 = true := rfl
theorem cert740 : CongruentPoints740.pts.all certRow = true := rfl
theorem cert_r2zzzc : Rank2Cert731.rows.all certR2 = true := rfl
theorem cert741 : CongruentPoints741.pts.all certRow = true := rfl
theorem cert_r2zzzd : Rank2Cert732.rows.all certR2 = true := rfl
theorem cert742 : CongruentPoints742.pts.all certRow = true := rfl
theorem cert_r2zzze : Rank2Cert733.rows.all certR2 = true := rfl
theorem cert743 : CongruentPoints743.pts.all certRow = true := rfl
theorem cert_r2zzzf : Rank2Cert734.rows.all certR2 = true := rfl
theorem cert744 : CongruentPoints744.pts.all certRow = true := rfl
theorem cert_r2zzzg : Rank2Cert735.rows.all certR2 = true := rfl
theorem cert745 : CongruentPoints745.pts.all certRow = true := rfl
theorem cert_r2zzzh : Rank2Cert736.rows.all certR2 = true := rfl
theorem cert746 : CongruentPoints746.pts.all certRow = true := rfl
theorem cert_r2zzzi : Rank2Cert737.rows.all certR2 = true := rfl
theorem cert747 : CongruentPoints747.pts.all certRow = true := rfl
theorem cert_r2zzzj : Rank2Cert738.rows.all certR2 = true := rfl
theorem cert748 : CongruentPoints748.pts.all certRow = true := rfl
theorem cert_r2zzzk : Rank2Cert739.rows.all certR2 = true := rfl
theorem cert749 : CongruentPoints749.pts.all certRow = true := rfl
theorem cert_r2zzzl : Rank2Cert740.rows.all certR2 = true := rfl
theorem cert750 : CongruentPoints750.pts.all certRow = true := rfl
theorem cert_r2zzzm : Rank2Cert741.rows.all certR2 = true := rfl
theorem cert751 : CongruentPoints751.pts.all certRow = true := rfl
theorem cert_r2zzzn : Rank2Cert742.rows.all certR2 = true := rfl
theorem cert752 : CongruentPoints752.pts.all certRow = true := rfl
theorem cert_r2zzzo : Rank2Cert743.rows.all certR2 = true := rfl
theorem cert753 : CongruentPoints753.pts.all certRow = true := rfl
theorem cert_r2zzzp : Rank2Cert744.rows.all certR2 = true := rfl
theorem cert754 : CongruentPoints754.pts.all certRow = true := rfl
theorem cert_r2zzzq : Rank2Cert745.rows.all certR2 = true := rfl
theorem cert755 : CongruentPoints755.pts.all certRow = true := rfl
theorem cert_r2zzzr : Rank2Cert746.rows.all certR2 = true := rfl
theorem cert756 : CongruentPoints756.pts.all certRow = true := rfl
theorem cert_r2zzzs : Rank2Cert747.rows.all certR2 = true := rfl
theorem cert757 : CongruentPoints757.pts.all certRow = true := rfl
theorem cert_r2zzzt : Rank2Cert748.rows.all certR2 = true := rfl
theorem cert758 : CongruentPoints758.pts.all certRow = true := rfl
theorem cert_r2zzzu : Rank2Cert749.rows.all certR2 = true := rfl
theorem cert759 : CongruentPoints759.pts.all certRow = true := rfl
theorem cert_r2zzzv : Rank2Cert750.rows.all certR2 = true := rfl
theorem cert760 : CongruentPoints760.pts.all certRow = true := rfl
theorem cert_r2zzzw : Rank2Cert751.rows.all certR2 = true := rfl
theorem cert761 : CongruentPoints761.pts.all certRow = true := rfl
theorem cert_r2zzzx : Rank2Cert752.rows.all certR2 = true := rfl
theorem cert762 : CongruentPoints762.pts.all certRow = true := rfl
theorem cert_r2zzzy : Rank2Cert753.rows.all certR2 = true := rfl
theorem cert763 : CongruentPoints763.pts.all certRow = true := rfl
theorem cert_r2zzzz : Rank2Cert754.rows.all certR2 = true := rfl
theorem cert764 : CongruentPoints764.pts.all certRow = true := rfl
theorem cert_r2zzzza : Rank2Cert755.rows.all certR2 = true := rfl
theorem cert765 : CongruentPoints765.pts.all certRow = true := rfl
theorem cert_r2zzzzb : Rank2Cert756.rows.all certR2 = true := rfl
theorem cert766 : CongruentPoints766.pts.all certRow = true := rfl
theorem cert_r2zzzzc : Rank2Cert757.rows.all certR2 = true := rfl
theorem cert767 : CongruentPoints767.pts.all certRow = true := rfl
theorem cert_r2zzzzd : Rank2Cert758.rows.all certR2 = true := rfl
theorem cert768 : CongruentPoints768.pts.all certRow = true := rfl
theorem cert_r2zzzze : Rank2Cert759.rows.all certR2 = true := rfl
theorem cert769 : CongruentPoints769.pts.all certRow = true := rfl
theorem cert_r2zzzzf : Rank2Cert760.rows.all certR2 = true := rfl
theorem cert770 : CongruentPoints770.pts.all certRow = true := rfl
theorem cert_r2zzzzg : Rank2Cert761.rows.all certR2 = true := rfl
theorem cert771 : CongruentPoints771.pts.all certRow = true := rfl
theorem cert_r2zzzzh : Rank2Cert762.rows.all certR2 = true := rfl
theorem cert772 : CongruentPoints772.pts.all certRow = true := rfl
theorem cert_r2zzzzi : Rank2Cert763.rows.all certR2 = true := rfl
theorem cert773 : CongruentPoints773.pts.all certRow = true := rfl
theorem cert_r2zzzzj : Rank2Cert764.rows.all certR2 = true := rfl
theorem cert774 : CongruentPoints774.pts.all certRow = true := rfl
theorem cert_r2zzzzk : Rank2Cert765.rows.all certR2 = true := rfl
theorem cert775 : CongruentPoints775.pts.all certRow = true := rfl
theorem cert_r2zzzzl : Rank2Cert766.rows.all certR2 = true := rfl
theorem cert776 : CongruentPoints776.pts.all certRow = true := rfl
theorem cert_r2zzzzm : Rank2Cert767.rows.all certR2 = true := rfl
theorem cert777 : CongruentPoints777.pts.all certRow = true := rfl
theorem cert_r2zzzzn : Rank2Cert768.rows.all certR2 = true := rfl
theorem cert778 : CongruentPoints778.pts.all certRow = true := rfl
theorem cert_r2zzzzo : Rank2Cert769.rows.all certR2 = true := rfl
theorem cert779 : CongruentPoints779.pts.all certRow = true := rfl
theorem cert_r2zzzzp : Rank2Cert770.rows.all certR2 = true := rfl
theorem cert780 : CongruentPoints780.pts.all certRow = true := rfl
theorem cert_r2zzzzq : Rank2Cert771.rows.all certR2 = true := rfl
theorem cert781 : CongruentPoints781.pts.all certRow = true := rfl
theorem cert_r2zzzzr : Rank2Cert772.rows.all certR2 = true := rfl
theorem cert782 : CongruentPoints782.pts.all certRow = true := rfl
theorem cert_r2zzzzs : Rank2Cert773.rows.all certR2 = true := rfl
theorem certHeeg1 : HeegnerPoints1.pts.all certRow = true := rfl
theorem cert783 : CongruentPoints783.pts.all certRow = true := rfl
theorem cert_r2zzzzt : Rank2Cert774.rows.all certR2 = true := rfl
theorem cert784 : CongruentPoints784.pts.all certRow = true := rfl
theorem cert_r2zzzzu : Rank2Cert775.rows.all certR2 = true := rfl
theorem cert785 : CongruentPoints785.pts.all certRow = true := rfl
theorem cert_r2zzzzv : Rank2Cert776.rows.all certR2 = true := rfl
theorem cert786 : CongruentPoints786.pts.all certRow = true := rfl
theorem cert_r2zzzzw : Rank2Cert777.rows.all certR2 = true := rfl
theorem cert787 : CongruentPoints787.pts.all certRow = true := rfl
theorem cert_r2zzzzx : Rank2Cert778.rows.all certR2 = true := rfl
theorem cert788 : CongruentPoints788.pts.all certRow = true := rfl
theorem cert_r2zzzzy : Rank2Cert779.rows.all certR2 = true := rfl
theorem cert789 : CongruentPoints789.pts.all certRow = true := rfl
theorem cert_r2zzzzz : Rank2Cert780.rows.all certR2 = true := rfl
theorem cert790 : CongruentPoints790.pts.all certRow = true := rfl
theorem cert_r2zzzzza : Rank2Cert781.rows.all certR2 = true := rfl
theorem cert791 : CongruentPoints791.pts.all certRow = true := rfl
theorem cert_r2zzzzzb : Rank2Cert782.rows.all certR2 = true := rfl
theorem cert792 : CongruentPoints792.pts.all certRow = true := rfl
theorem cert_r2zzzzzc : Rank2Cert783.rows.all certR2 = true := rfl
theorem cert793 : CongruentPoints793.pts.all certRow = true := rfl
theorem cert_r2zzzzzd : Rank2Cert784.rows.all certR2 = true := rfl
theorem cert794 : CongruentPoints794.pts.all certRow = true := rfl
theorem cert_r2zzzzze : Rank2Cert785.rows.all certR2 = true := rfl
theorem cert795 : CongruentPoints795.pts.all certRow = true := rfl
theorem cert_r2zzzzzf : Rank2Cert786.rows.all certR2 = true := rfl
theorem cert796 : CongruentPoints796.pts.all certRow = true := rfl
theorem cert_r2zzzzzg : Rank2Cert787.rows.all certR2 = true := rfl
theorem cert797 : CongruentPoints797.pts.all certRow = true := rfl
theorem cert_r2zzzzzh : Rank2Cert788.rows.all certR2 = true := rfl
theorem cert798 : CongruentPoints798.pts.all certRow = true := rfl
theorem cert_r2zzzzzi : Rank2Cert789.rows.all certR2 = true := rfl
theorem cert799 : CongruentPoints799.pts.all certRow = true := rfl
theorem cert_r2zzzzzj : Rank2Cert790.rows.all certR2 = true := rfl
theorem cert800 : CongruentPoints800.pts.all certRow = true := rfl
theorem cert_r2zzzzzk : Rank2Cert791.rows.all certR2 = true := rfl
theorem cert801 : CongruentPoints801.pts.all certRow = true := rfl
theorem cert_r2zzzzzl : Rank2Cert792.rows.all certR2 = true := rfl
theorem cert802 : CongruentPoints802.pts.all certRow = true := rfl
theorem cert_r2zzzzzm : Rank2Cert793.rows.all certR2 = true := rfl
theorem cert803 : CongruentPoints803.pts.all certRow = true := rfl
theorem cert_r2zzzzzn : Rank2Cert794.rows.all certR2 = true := rfl
theorem cert804 : CongruentPoints804.pts.all certRow = true := rfl
theorem cert_r2zzzzzo : Rank2Cert795.rows.all certR2 = true := rfl
theorem cert805 : CongruentPoints805.pts.all certRow = true := rfl
theorem cert_r2zzzzzp : Rank2Cert796.rows.all certR2 = true := rfl
theorem cert_r2 : Rank2Cert.rows.all certR2 = true := rfl

/-- **Every n with a listed point is a congruent number.** -/
theorem congruent0 : ∀ x, x ∈ pts0 → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) pts0 cert0
theorem congruent5 : ∀ x, x ∈ CongruentPoints5.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints5.pts cert5
theorem congruent6 : ∀ x, x ∈ CongruentPoints6.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints6.pts cert6
theorem congruent7 : ∀ x, x ∈ CongruentPoints7.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints7.pts cert7
theorem congruent8 : ∀ x, x ∈ CongruentPoints8.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints8.pts cert8
theorem congruent_rank2 : ∀ x, x ∈ Rank2Cert.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert.rows cert_r2

theorem congruent_rank2b : ∀ x, x ∈ Rank2Cert2.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert2.rows cert_r2b

theorem congruent9 : ∀ x, x ∈ CongruentPoints9.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints9.pts cert9
theorem congruent_rank2c : ∀ x, x ∈ Rank2Cert3.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert3.rows cert_r2c

theorem congruent10 : ∀ x, x ∈ CongruentPoints10.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints10.pts cert10
theorem congruent_rank2d : ∀ x, x ∈ Rank2Cert4.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert4.rows cert_r2d

theorem congruent11 : ∀ x, x ∈ CongruentPoints11.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints11.pts cert11
theorem congruent_rank2e : ∀ x, x ∈ Rank2Cert5.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert5.rows cert_r2e

theorem congruent12 : ∀ x, x ∈ CongruentPoints12.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints12.pts cert12
theorem congruent_rank2f : ∀ x, x ∈ Rank2Cert6.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert6.rows cert_r2f

theorem congruent13 : ∀ x, x ∈ CongruentPoints13.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints13.pts cert13
theorem congruent_rank2g : ∀ x, x ∈ Rank2Cert7.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert7.rows cert_r2g

theorem congruent14 : ∀ x, x ∈ CongruentPoints14.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints14.pts cert14
theorem congruent_rank2h : ∀ x, x ∈ Rank2Cert8.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert8.rows cert_r2h

theorem congruent15 : ∀ x, x ∈ CongruentPoints15.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints15.pts cert15
theorem congruent_rank2i : ∀ x, x ∈ Rank2Cert9.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert9.rows cert_r2i

theorem congruent16 : ∀ x, x ∈ CongruentPoints16.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints16.pts cert16
theorem congruent_rank2j : ∀ x, x ∈ Rank2Cert10.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert10.rows cert_r2j

theorem congruent17 : ∀ x, x ∈ CongruentPoints17.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints17.pts cert17
theorem congruent_rank2k : ∀ x, x ∈ Rank2Cert11.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert11.rows cert_r2k

theorem congruent18 : ∀ x, x ∈ CongruentPoints18.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints18.pts cert18
theorem congruent_rank2l : ∀ x, x ∈ Rank2Cert12.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert12.rows cert_r2l

theorem congruent19 : ∀ x, x ∈ CongruentPoints19.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints19.pts cert19
theorem congruent_rank2m : ∀ x, x ∈ Rank2Cert13.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert13.rows cert_r2m

theorem congruent20 : ∀ x, x ∈ CongruentPoints20.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints20.pts cert20
theorem congruent_rank2n : ∀ x, x ∈ Rank2Cert14.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert14.rows cert_r2n

theorem congruent21 : ∀ x, x ∈ CongruentPoints21.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints21.pts cert21
theorem congruent_rank2o : ∀ x, x ∈ Rank2Cert15.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert15.rows cert_r2o

theorem congruent22 : ∀ x, x ∈ CongruentPoints22.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints22.pts cert22
theorem congruent_rank2p : ∀ x, x ∈ Rank2Cert16.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert16.rows cert_r2p

theorem congruent23 : ∀ x, x ∈ CongruentPoints23.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints23.pts cert23
theorem congruent_rank2q : ∀ x, x ∈ Rank2Cert17.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert17.rows cert_r2q

theorem congruent24 : ∀ x, x ∈ CongruentPoints24.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints24.pts cert24
theorem congruent_rank2r : ∀ x, x ∈ Rank2Cert18.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert18.rows cert_r2r

theorem congruent25 : ∀ x, x ∈ CongruentPoints25.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints25.pts cert25
theorem congruent_rank2s : ∀ x, x ∈ Rank2Cert19.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert19.rows cert_r2s

theorem congruent26 : ∀ x, x ∈ CongruentPoints26.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints26.pts cert26
theorem congruent_rank2t : ∀ x, x ∈ Rank2Cert20.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert20.rows cert_r2t

theorem congruent27 : ∀ x, x ∈ CongruentPoints27.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints27.pts cert27
theorem congruent_rank2u : ∀ x, x ∈ Rank2Cert21.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert21.rows cert_r2u

theorem congruent28 : ∀ x, x ∈ CongruentPoints28.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints28.pts cert28
theorem congruent_rank2v : ∀ x, x ∈ Rank2Cert22.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert22.rows cert_r2v

theorem congruent29 : ∀ x, x ∈ CongruentPoints29.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints29.pts cert29
theorem congruent_rank2w : ∀ x, x ∈ Rank2Cert23.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert23.rows cert_r2w

theorem congruent30 : ∀ x, x ∈ CongruentPoints30.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints30.pts cert30
theorem congruent_rank2x : ∀ x, x ∈ Rank2Cert24.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert24.rows cert_r2x

theorem congruent31 : ∀ x, x ∈ CongruentPoints31.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints31.pts cert31
theorem congruent_rank2y : ∀ x, x ∈ Rank2Cert25.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert25.rows cert_r2y

theorem congruent32 : ∀ x, x ∈ CongruentPoints32.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints32.pts cert32
theorem congruent_rank2z : ∀ x, x ∈ Rank2Cert26.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert26.rows cert_r2z

theorem congruent33 : ∀ x, x ∈ CongruentPoints33.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints33.pts cert33
theorem congruent_rank2aa : ∀ x, x ∈ Rank2Cert27.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert27.rows cert_r2aa

theorem congruent34 : ∀ x, x ∈ CongruentPoints34.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints34.pts cert34

theorem congruent35 : ∀ x, x ∈ CongruentPoints35.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints35.pts cert35
theorem congruent_rank2ab : ∀ x, x ∈ Rank2Cert28.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert28.rows cert_r2ab

theorem congruent36 : ∀ x, x ∈ CongruentPoints36.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints36.pts cert36
theorem congruent_rank2ac : ∀ x, x ∈ Rank2Cert29.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert29.rows cert_r2ac

theorem congruent37 : ∀ x, x ∈ CongruentPoints37.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints37.pts cert37
theorem congruent_rank2ad : ∀ x, x ∈ Rank2Cert30.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert30.rows cert_r2ad

theorem congruent38 : ∀ x, x ∈ CongruentPoints38.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints38.pts cert38
theorem congruent_rank2ae : ∀ x, x ∈ Rank2Cert31.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert31.rows cert_r2ae

theorem congruent39 : ∀ x, x ∈ CongruentPoints39.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints39.pts cert39
theorem congruent_rank2af : ∀ x, x ∈ Rank2Cert32.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert32.rows cert_r2af

theorem congruent40 : ∀ x, x ∈ CongruentPoints40.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints40.pts cert40
theorem congruent_rank2ag : ∀ x, x ∈ Rank2Cert33.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert33.rows cert_r2ag

theorem congruent41 : ∀ x, x ∈ CongruentPoints41.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints41.pts cert41
theorem congruent_rank2ah : ∀ x, x ∈ Rank2Cert34.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert34.rows cert_r2ah

theorem congruent42 : ∀ x, x ∈ CongruentPoints42.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints42.pts cert42
theorem congruent_rank2ai : ∀ x, x ∈ Rank2Cert35.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert35.rows cert_r2ai

theorem congruent43 : ∀ x, x ∈ CongruentPoints43.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints43.pts cert43
theorem congruent_rank2aj : ∀ x, x ∈ Rank2Cert36.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert36.rows cert_r2aj

theorem congruent44 : ∀ x, x ∈ CongruentPoints44.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints44.pts cert44
theorem congruent_rank2ak : ∀ x, x ∈ Rank2Cert37.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert37.rows cert_r2ak

theorem congruent45 : ∀ x, x ∈ CongruentPoints45.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints45.pts cert45
theorem congruent_rank2al : ∀ x, x ∈ Rank2Cert38.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert38.rows cert_r2al

theorem congruent46 : ∀ x, x ∈ CongruentPoints46.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints46.pts cert46
theorem congruent_rank2am : ∀ x, x ∈ Rank2Cert39.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert39.rows cert_r2am

theorem congruent47 : ∀ x, x ∈ CongruentPoints47.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints47.pts cert47
theorem congruent_rank2an : ∀ x, x ∈ Rank2Cert40.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert40.rows cert_r2an

theorem congruent48 : ∀ x, x ∈ CongruentPoints48.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints48.pts cert48
theorem congruent_rank2ao : ∀ x, x ∈ Rank2Cert41.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert41.rows cert_r2ao

theorem congruent49 : ∀ x, x ∈ CongruentPoints49.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints49.pts cert49
theorem congruent_rank2ap : ∀ x, x ∈ Rank2Cert42.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert42.rows cert_r2ap

theorem congruent50 : ∀ x, x ∈ CongruentPoints50.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints50.pts cert50
theorem congruent_rank2aq : ∀ x, x ∈ Rank2Cert43.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert43.rows cert_r2aq

theorem congruent51 : ∀ x, x ∈ CongruentPoints51.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints51.pts cert51
theorem congruent_rank2ar : ∀ x, x ∈ Rank2Cert44.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert44.rows cert_r2ar

theorem congruent52 : ∀ x, x ∈ CongruentPoints52.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints52.pts cert52
theorem congruent_rank2as : ∀ x, x ∈ Rank2Cert45.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert45.rows cert_r2as

theorem congruent53 : ∀ x, x ∈ CongruentPoints53.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints53.pts cert53
theorem congruent_rank2at : ∀ x, x ∈ Rank2Cert46.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert46.rows cert_r2at

theorem congruent54 : ∀ x, x ∈ CongruentPoints54.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints54.pts cert54
theorem congruent_rank2au : ∀ x, x ∈ Rank2Cert47.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert47.rows cert_r2au

theorem congruent55 : ∀ x, x ∈ CongruentPoints55.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints55.pts cert55
theorem congruent_rank2av : ∀ x, x ∈ Rank2Cert48.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert48.rows cert_r2av

theorem congruent56 : ∀ x, x ∈ CongruentPoints56.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints56.pts cert56
theorem congruent_rank2aw : ∀ x, x ∈ Rank2Cert49.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert49.rows cert_r2aw

theorem congruent57 : ∀ x, x ∈ CongruentPoints57.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints57.pts cert57
theorem congruent_rank2ax : ∀ x, x ∈ Rank2Cert50.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert50.rows cert_r2ax

theorem congruent58 : ∀ x, x ∈ CongruentPoints58.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints58.pts cert58
theorem congruent_rank2ay : ∀ x, x ∈ Rank2Cert51.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert51.rows cert_r2ay

theorem congruent59 : ∀ x, x ∈ CongruentPoints59.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints59.pts cert59
theorem congruent_rank2az : ∀ x, x ∈ Rank2Cert52.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert52.rows cert_r2az

theorem congruent60 : ∀ x, x ∈ CongruentPoints60.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints60.pts cert60
theorem congruent_rank2ba : ∀ x, x ∈ Rank2Cert53.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert53.rows cert_r2ba

theorem congruent61 : ∀ x, x ∈ CongruentPoints61.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints61.pts cert61
theorem congruent_rank2bb : ∀ x, x ∈ Rank2Cert54.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert54.rows cert_r2bb

theorem congruent62 : ∀ x, x ∈ CongruentPoints62.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints62.pts cert62
theorem congruent_rank2bc : ∀ x, x ∈ Rank2Cert55.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert55.rows cert_r2bc

theorem congruent63 : ∀ x, x ∈ CongruentPoints63.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints63.pts cert63
theorem congruent_rank2bd : ∀ x, x ∈ Rank2Cert56.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert56.rows cert_r2bd

theorem congruent64 : ∀ x, x ∈ CongruentPoints64.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints64.pts cert64
theorem congruent_rank2be : ∀ x, x ∈ Rank2Cert57.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert57.rows cert_r2be

theorem congruent65 : ∀ x, x ∈ CongruentPoints65.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints65.pts cert65
theorem congruent_rank2bf : ∀ x, x ∈ Rank2Cert58.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert58.rows cert_r2bf

theorem congruent66 : ∀ x, x ∈ CongruentPoints66.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints66.pts cert66
theorem congruent_rank2bg : ∀ x, x ∈ Rank2Cert59.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert59.rows cert_r2bg

theorem congruent67 : ∀ x, x ∈ CongruentPoints67.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints67.pts cert67
theorem congruent_rank2bh : ∀ x, x ∈ Rank2Cert60.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert60.rows cert_r2bh

theorem congruent68 : ∀ x, x ∈ CongruentPoints68.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints68.pts cert68
theorem congruent_rank2bi : ∀ x, x ∈ Rank2Cert61.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert61.rows cert_r2bi

theorem congruent69 : ∀ x, x ∈ CongruentPoints69.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints69.pts cert69
theorem congruent_rank2bj : ∀ x, x ∈ Rank2Cert62.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert62.rows cert_r2bj

theorem congruent70 : ∀ x, x ∈ CongruentPoints70.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints70.pts cert70
theorem congruent_rank2bk : ∀ x, x ∈ Rank2Cert63.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert63.rows cert_r2bk

theorem congruent71 : ∀ x, x ∈ CongruentPoints71.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints71.pts cert71
theorem congruent_rank2bl : ∀ x, x ∈ Rank2Cert64.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert64.rows cert_r2bl

theorem congruent72 : ∀ x, x ∈ CongruentPoints72.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints72.pts cert72
theorem congruent_rank2bm : ∀ x, x ∈ Rank2Cert65.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert65.rows cert_r2bm

theorem congruent73 : ∀ x, x ∈ CongruentPoints73.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints73.pts cert73
theorem congruent_rank2bn : ∀ x, x ∈ Rank2Cert66.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert66.rows cert_r2bn

theorem congruent74 : ∀ x, x ∈ CongruentPoints74.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints74.pts cert74

theorem congruent75 : ∀ x, x ∈ CongruentPoints75.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints75.pts cert75

theorem congruent76 : ∀ x, x ∈ CongruentPoints76.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints76.pts cert76
theorem congruent_rank2bo : ∀ x, x ∈ Rank2Cert67.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert67.rows cert_r2bo

theorem congruent77 : ∀ x, x ∈ CongruentPoints77.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints77.pts cert77
theorem congruent_rank2bp : ∀ x, x ∈ Rank2Cert68.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert68.rows cert_r2bp

theorem congruent78 : ∀ x, x ∈ CongruentPoints78.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints78.pts cert78
theorem congruent_rank2bq : ∀ x, x ∈ Rank2Cert69.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert69.rows cert_r2bq

theorem congruent79 : ∀ x, x ∈ CongruentPoints79.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints79.pts cert79
theorem congruent_rank2br : ∀ x, x ∈ Rank2Cert70.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert70.rows cert_r2br

theorem congruent80 : ∀ x, x ∈ CongruentPoints80.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints80.pts cert80
theorem congruent_rank2bs : ∀ x, x ∈ Rank2Cert71.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert71.rows cert_r2bs

theorem congruent81 : ∀ x, x ∈ CongruentPoints81.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints81.pts cert81
theorem congruent_rank2bt : ∀ x, x ∈ Rank2Cert72.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert72.rows cert_r2bt

theorem congruent82 : ∀ x, x ∈ CongruentPoints82.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints82.pts cert82
theorem congruent_rank2bu : ∀ x, x ∈ Rank2Cert73.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert73.rows cert_r2bu

theorem congruent83 : ∀ x, x ∈ CongruentPoints83.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints83.pts cert83
theorem congruent_rank2bv : ∀ x, x ∈ Rank2Cert74.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert74.rows cert_r2bv

theorem congruent84 : ∀ x, x ∈ CongruentPoints84.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints84.pts cert84
theorem congruent_rank2bw : ∀ x, x ∈ Rank2Cert75.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert75.rows cert_r2bw

theorem congruent85 : ∀ x, x ∈ CongruentPoints85.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints85.pts cert85
theorem congruent_rank2bx : ∀ x, x ∈ Rank2Cert76.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert76.rows cert_r2bx

theorem congruent86 : ∀ x, x ∈ CongruentPoints86.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints86.pts cert86
theorem congruent_rank2by : ∀ x, x ∈ Rank2Cert77.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert77.rows cert_r2by

theorem congruent87 : ∀ x, x ∈ CongruentPoints87.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints87.pts cert87
theorem congruent_rank2bz : ∀ x, x ∈ Rank2Cert78.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert78.rows cert_r2bz

theorem congruent88 : ∀ x, x ∈ CongruentPoints88.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints88.pts cert88
theorem congruent_rank2ca : ∀ x, x ∈ Rank2Cert79.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert79.rows cert_r2ca

theorem congruent89 : ∀ x, x ∈ CongruentPoints89.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints89.pts cert89
theorem congruent_rank2cb : ∀ x, x ∈ Rank2Cert80.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert80.rows cert_r2cb

theorem congruent90 : ∀ x, x ∈ CongruentPoints90.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints90.pts cert90
theorem congruent_rank2cc : ∀ x, x ∈ Rank2Cert81.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert81.rows cert_r2cc

theorem congruent91 : ∀ x, x ∈ CongruentPoints91.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints91.pts cert91
theorem congruent_rank2cd : ∀ x, x ∈ Rank2Cert82.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert82.rows cert_r2cd

theorem congruent92 : ∀ x, x ∈ CongruentPoints92.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints92.pts cert92
theorem congruent_rank2ce : ∀ x, x ∈ Rank2Cert83.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert83.rows cert_r2ce

theorem congruent93 : ∀ x, x ∈ CongruentPoints93.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints93.pts cert93
theorem congruent_rank2cf : ∀ x, x ∈ Rank2Cert84.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert84.rows cert_r2cf

theorem congruent94 : ∀ x, x ∈ CongruentPoints94.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints94.pts cert94
theorem congruent_rank2cg : ∀ x, x ∈ Rank2Cert85.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert85.rows cert_r2cg

theorem congruent95 : ∀ x, x ∈ CongruentPoints95.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints95.pts cert95
theorem congruent_rank2ch : ∀ x, x ∈ Rank2Cert86.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert86.rows cert_r2ch

theorem congruent96 : ∀ x, x ∈ CongruentPoints96.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints96.pts cert96
theorem congruent_rank2ci : ∀ x, x ∈ Rank2Cert87.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert87.rows cert_r2ci

theorem congruent97 : ∀ x, x ∈ CongruentPoints97.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints97.pts cert97
theorem congruent_rank2cj : ∀ x, x ∈ Rank2Cert88.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert88.rows cert_r2cj

theorem congruent98 : ∀ x, x ∈ CongruentPoints98.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints98.pts cert98
theorem congruent_rank2ck : ∀ x, x ∈ Rank2Cert89.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert89.rows cert_r2ck

theorem congruent99 : ∀ x, x ∈ CongruentPoints99.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints99.pts cert99
theorem congruent_rank2cl : ∀ x, x ∈ Rank2Cert90.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert90.rows cert_r2cl

theorem congruent100 : ∀ x, x ∈ CongruentPoints100.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints100.pts cert100
theorem congruent_rank2cm : ∀ x, x ∈ Rank2Cert91.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert91.rows cert_r2cm

theorem congruent101 : ∀ x, x ∈ CongruentPoints101.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints101.pts cert101
theorem congruent_rank2cn : ∀ x, x ∈ Rank2Cert92.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert92.rows cert_r2cn

theorem congruent102 : ∀ x, x ∈ CongruentPoints102.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints102.pts cert102
theorem congruent_rank2co : ∀ x, x ∈ Rank2Cert93.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert93.rows cert_r2co

theorem congruent103 : ∀ x, x ∈ CongruentPoints103.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints103.pts cert103
theorem congruent_rank2cp : ∀ x, x ∈ Rank2Cert94.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert94.rows cert_r2cp

theorem congruent104 : ∀ x, x ∈ CongruentPoints104.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints104.pts cert104
theorem congruent_rank2cq : ∀ x, x ∈ Rank2Cert95.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert95.rows cert_r2cq

theorem congruent105 : ∀ x, x ∈ CongruentPoints105.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints105.pts cert105
theorem congruent_rank2cr : ∀ x, x ∈ Rank2Cert96.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert96.rows cert_r2cr

theorem congruent106 : ∀ x, x ∈ CongruentPoints106.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints106.pts cert106
theorem congruent_rank2cs : ∀ x, x ∈ Rank2Cert97.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert97.rows cert_r2cs

theorem congruent107 : ∀ x, x ∈ CongruentPoints107.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints107.pts cert107
theorem congruent_rank2ct : ∀ x, x ∈ Rank2Cert98.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert98.rows cert_r2ct

theorem congruent108 : ∀ x, x ∈ CongruentPoints108.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints108.pts cert108
theorem congruent_rank2cu : ∀ x, x ∈ Rank2Cert99.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert99.rows cert_r2cu

theorem congruent109 : ∀ x, x ∈ CongruentPoints109.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints109.pts cert109
theorem congruent_rank2cv : ∀ x, x ∈ Rank2Cert100.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert100.rows cert_r2cv

theorem congruent110 : ∀ x, x ∈ CongruentPoints110.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints110.pts cert110
theorem congruent_rank2cw : ∀ x, x ∈ Rank2Cert101.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert101.rows cert_r2cw

theorem congruent111 : ∀ x, x ∈ CongruentPoints111.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints111.pts cert111
theorem congruent_rank2cx : ∀ x, x ∈ Rank2Cert102.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert102.rows cert_r2cx

theorem congruent112 : ∀ x, x ∈ CongruentPoints112.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints112.pts cert112
theorem congruent_rank2cy : ∀ x, x ∈ Rank2Cert103.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert103.rows cert_r2cy

theorem congruent113 : ∀ x, x ∈ CongruentPoints113.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints113.pts cert113
theorem congruent_rank2cz : ∀ x, x ∈ Rank2Cert104.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert104.rows cert_r2cz

theorem congruent114 : ∀ x, x ∈ CongruentPoints114.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints114.pts cert114
theorem congruent_rank2da : ∀ x, x ∈ Rank2Cert105.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert105.rows cert_r2da

theorem congruent115 : ∀ x, x ∈ CongruentPoints115.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints115.pts cert115
theorem congruent_rank2db : ∀ x, x ∈ Rank2Cert106.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert106.rows cert_r2db

theorem congruent116 : ∀ x, x ∈ CongruentPoints116.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints116.pts cert116
theorem congruent_rank2dc : ∀ x, x ∈ Rank2Cert107.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert107.rows cert_r2dc

theorem congruent117 : ∀ x, x ∈ CongruentPoints117.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints117.pts cert117
theorem congruent_rank2dd : ∀ x, x ∈ Rank2Cert108.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert108.rows cert_r2dd

theorem congruent118 : ∀ x, x ∈ CongruentPoints118.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints118.pts cert118
theorem congruent_rank2de : ∀ x, x ∈ Rank2Cert109.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert109.rows cert_r2de

theorem congruent119 : ∀ x, x ∈ CongruentPoints119.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints119.pts cert119
theorem congruent_rank2df : ∀ x, x ∈ Rank2Cert110.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert110.rows cert_r2df

theorem congruent120 : ∀ x, x ∈ CongruentPoints120.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints120.pts cert120
theorem congruent_rank2dg : ∀ x, x ∈ Rank2Cert111.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert111.rows cert_r2dg

theorem congruent121 : ∀ x, x ∈ CongruentPoints121.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints121.pts cert121
theorem congruent_rank2dh : ∀ x, x ∈ Rank2Cert112.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert112.rows cert_r2dh

theorem congruent122 : ∀ x, x ∈ CongruentPoints122.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints122.pts cert122
theorem congruent_rank2di : ∀ x, x ∈ Rank2Cert113.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert113.rows cert_r2di

theorem congruent123 : ∀ x, x ∈ CongruentPoints123.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints123.pts cert123
theorem congruent_rank2dj : ∀ x, x ∈ Rank2Cert114.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert114.rows cert_r2dj

theorem congruent124 : ∀ x, x ∈ CongruentPoints124.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints124.pts cert124
theorem congruent_rank2dk : ∀ x, x ∈ Rank2Cert115.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert115.rows cert_r2dk

theorem congruent125 : ∀ x, x ∈ CongruentPoints125.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints125.pts cert125
theorem congruent_rank2dl : ∀ x, x ∈ Rank2Cert116.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert116.rows cert_r2dl

theorem congruent126 : ∀ x, x ∈ CongruentPoints126.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints126.pts cert126
theorem congruent_rank2dm : ∀ x, x ∈ Rank2Cert117.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert117.rows cert_r2dm

theorem congruent127 : ∀ x, x ∈ CongruentPoints127.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints127.pts cert127
theorem congruent_rank2dn : ∀ x, x ∈ Rank2Cert118.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert118.rows cert_r2dn

theorem congruent128 : ∀ x, x ∈ CongruentPoints128.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints128.pts cert128
theorem congruent_rank2do : ∀ x, x ∈ Rank2Cert119.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert119.rows cert_r2do

theorem congruent129 : ∀ x, x ∈ CongruentPoints129.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints129.pts cert129
theorem congruent_rank2dp : ∀ x, x ∈ Rank2Cert120.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert120.rows cert_r2dp

theorem congruent130 : ∀ x, x ∈ CongruentPoints130.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints130.pts cert130
theorem congruent_rank2dq : ∀ x, x ∈ Rank2Cert121.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert121.rows cert_r2dq

theorem congruent131 : ∀ x, x ∈ CongruentPoints131.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints131.pts cert131
theorem congruent_rank2dr : ∀ x, x ∈ Rank2Cert122.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert122.rows cert_r2dr

theorem congruent132 : ∀ x, x ∈ CongruentPoints132.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints132.pts cert132
theorem congruent_rank2ds : ∀ x, x ∈ Rank2Cert123.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert123.rows cert_r2ds

theorem congruent133 : ∀ x, x ∈ CongruentPoints133.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints133.pts cert133
theorem congruent_rank2dt : ∀ x, x ∈ Rank2Cert124.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert124.rows cert_r2dt

theorem congruent134 : ∀ x, x ∈ CongruentPoints134.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints134.pts cert134
theorem congruent_rank2du : ∀ x, x ∈ Rank2Cert125.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert125.rows cert_r2du

theorem congruent135 : ∀ x, x ∈ CongruentPoints135.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints135.pts cert135
theorem congruent_rank2dv : ∀ x, x ∈ Rank2Cert126.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert126.rows cert_r2dv

theorem congruent136 : ∀ x, x ∈ CongruentPoints136.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints136.pts cert136
theorem congruent_rank2dw : ∀ x, x ∈ Rank2Cert127.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert127.rows cert_r2dw

theorem congruent137 : ∀ x, x ∈ CongruentPoints137.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints137.pts cert137
theorem congruent_rank2dx : ∀ x, x ∈ Rank2Cert128.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert128.rows cert_r2dx

theorem congruent138 : ∀ x, x ∈ CongruentPoints138.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints138.pts cert138
theorem congruent_rank2dy : ∀ x, x ∈ Rank2Cert129.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert129.rows cert_r2dy

theorem congruent139 : ∀ x, x ∈ CongruentPoints139.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints139.pts cert139
theorem congruent_rank2dz : ∀ x, x ∈ Rank2Cert130.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert130.rows cert_r2dz

theorem congruent140 : ∀ x, x ∈ CongruentPoints140.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints140.pts cert140
theorem congruent_rank2ea : ∀ x, x ∈ Rank2Cert131.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert131.rows cert_r2ea

theorem congruent141 : ∀ x, x ∈ CongruentPoints141.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints141.pts cert141
theorem congruent_rank2eb : ∀ x, x ∈ Rank2Cert132.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert132.rows cert_r2eb

theorem congruent142 : ∀ x, x ∈ CongruentPoints142.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints142.pts cert142
theorem congruent_rank2ec : ∀ x, x ∈ Rank2Cert133.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert133.rows cert_r2ec

theorem congruent143 : ∀ x, x ∈ CongruentPoints143.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints143.pts cert143
theorem congruent_rank2ed : ∀ x, x ∈ Rank2Cert134.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert134.rows cert_r2ed

theorem congruent144 : ∀ x, x ∈ CongruentPoints144.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints144.pts cert144
theorem congruent_rank2ee : ∀ x, x ∈ Rank2Cert135.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert135.rows cert_r2ee

theorem congruent145 : ∀ x, x ∈ CongruentPoints145.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints145.pts cert145
theorem congruent_rank2ef : ∀ x, x ∈ Rank2Cert136.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert136.rows cert_r2ef

theorem congruent146 : ∀ x, x ∈ CongruentPoints146.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints146.pts cert146
theorem congruent_rank2eg : ∀ x, x ∈ Rank2Cert137.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert137.rows cert_r2eg

theorem congruent147 : ∀ x, x ∈ CongruentPoints147.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints147.pts cert147
theorem congruent_rank2eh : ∀ x, x ∈ Rank2Cert138.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert138.rows cert_r2eh

theorem congruent148 : ∀ x, x ∈ CongruentPoints148.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints148.pts cert148
theorem congruent_rank2ei : ∀ x, x ∈ Rank2Cert139.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert139.rows cert_r2ei

theorem congruent149 : ∀ x, x ∈ CongruentPoints149.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints149.pts cert149
theorem congruent_rank2ej : ∀ x, x ∈ Rank2Cert140.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert140.rows cert_r2ej

theorem congruent150 : ∀ x, x ∈ CongruentPoints150.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints150.pts cert150
theorem congruent_rank2ek : ∀ x, x ∈ Rank2Cert141.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert141.rows cert_r2ek

theorem congruent151 : ∀ x, x ∈ CongruentPoints151.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints151.pts cert151
theorem congruent_rank2el : ∀ x, x ∈ Rank2Cert142.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert142.rows cert_r2el

theorem congruent152 : ∀ x, x ∈ CongruentPoints152.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints152.pts cert152
theorem congruent_rank2em : ∀ x, x ∈ Rank2Cert143.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert143.rows cert_r2em

theorem congruent153 : ∀ x, x ∈ CongruentPoints153.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints153.pts cert153
theorem congruent_rank2en : ∀ x, x ∈ Rank2Cert144.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert144.rows cert_r2en

theorem congruent154 : ∀ x, x ∈ CongruentPoints154.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints154.pts cert154
theorem congruent_rank2eo : ∀ x, x ∈ Rank2Cert145.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert145.rows cert_r2eo

theorem congruent155 : ∀ x, x ∈ CongruentPoints155.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints155.pts cert155
theorem congruent_rank2ep : ∀ x, x ∈ Rank2Cert146.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert146.rows cert_r2ep

theorem congruent156 : ∀ x, x ∈ CongruentPoints156.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints156.pts cert156
theorem congruent_rank2eq : ∀ x, x ∈ Rank2Cert147.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert147.rows cert_r2eq

theorem congruent157 : ∀ x, x ∈ CongruentPoints157.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints157.pts cert157
theorem congruent_rank2er : ∀ x, x ∈ Rank2Cert148.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert148.rows cert_r2er

theorem congruent158 : ∀ x, x ∈ CongruentPoints158.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints158.pts cert158
theorem congruent_rank2es : ∀ x, x ∈ Rank2Cert149.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert149.rows cert_r2es

theorem congruent159 : ∀ x, x ∈ CongruentPoints159.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints159.pts cert159
theorem congruent_rank2et : ∀ x, x ∈ Rank2Cert150.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert150.rows cert_r2et

theorem congruent160 : ∀ x, x ∈ CongruentPoints160.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints160.pts cert160
theorem congruent_rank2eu : ∀ x, x ∈ Rank2Cert151.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert151.rows cert_r2eu

theorem congruent161 : ∀ x, x ∈ CongruentPoints161.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints161.pts cert161
theorem congruent_rank2ev : ∀ x, x ∈ Rank2Cert152.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert152.rows cert_r2ev

theorem congruent162 : ∀ x, x ∈ CongruentPoints162.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints162.pts cert162
theorem congruent_rank2ew : ∀ x, x ∈ Rank2Cert153.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert153.rows cert_r2ew

theorem congruent163 : ∀ x, x ∈ CongruentPoints163.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints163.pts cert163
theorem congruent_rank2ex : ∀ x, x ∈ Rank2Cert154.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert154.rows cert_r2ex

theorem congruent164 : ∀ x, x ∈ CongruentPoints164.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints164.pts cert164
theorem congruent_rank2ey : ∀ x, x ∈ Rank2Cert155.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert155.rows cert_r2ey

theorem congruent165 : ∀ x, x ∈ CongruentPoints165.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints165.pts cert165
theorem congruent_rank2ez : ∀ x, x ∈ Rank2Cert156.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert156.rows cert_r2ez

theorem congruent166 : ∀ x, x ∈ CongruentPoints166.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints166.pts cert166
theorem congruent_rank2fa : ∀ x, x ∈ Rank2Cert157.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert157.rows cert_r2fa

theorem congruent167 : ∀ x, x ∈ CongruentPoints167.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints167.pts cert167
theorem congruent_rank2fb : ∀ x, x ∈ Rank2Cert158.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert158.rows cert_r2fb

theorem congruent168 : ∀ x, x ∈ CongruentPoints168.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints168.pts cert168
theorem congruent_rank2fc : ∀ x, x ∈ Rank2Cert159.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert159.rows cert_r2fc

theorem congruent169 : ∀ x, x ∈ CongruentPoints169.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints169.pts cert169
theorem congruent_rank2fd : ∀ x, x ∈ Rank2Cert160.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert160.rows cert_r2fd

theorem congruent170 : ∀ x, x ∈ CongruentPoints170.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints170.pts cert170
theorem congruent_rank2fe : ∀ x, x ∈ Rank2Cert161.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert161.rows cert_r2fe

theorem congruent171 : ∀ x, x ∈ CongruentPoints171.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints171.pts cert171
theorem congruent_rank2ff : ∀ x, x ∈ Rank2Cert162.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert162.rows cert_r2ff

theorem congruent172 : ∀ x, x ∈ CongruentPoints172.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints172.pts cert172
theorem congruent_rank2fg : ∀ x, x ∈ Rank2Cert163.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert163.rows cert_r2fg

theorem congruent173 : ∀ x, x ∈ CongruentPoints173.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints173.pts cert173
theorem congruent_rank2fh : ∀ x, x ∈ Rank2Cert164.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert164.rows cert_r2fh

theorem congruent174 : ∀ x, x ∈ CongruentPoints174.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints174.pts cert174
theorem congruent_rank2fi : ∀ x, x ∈ Rank2Cert165.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert165.rows cert_r2fi

theorem congruent175 : ∀ x, x ∈ CongruentPoints175.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints175.pts cert175
theorem congruent_rank2fj : ∀ x, x ∈ Rank2Cert166.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert166.rows cert_r2fj

theorem congruent176 : ∀ x, x ∈ CongruentPoints176.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints176.pts cert176
theorem congruent_rank2fk : ∀ x, x ∈ Rank2Cert167.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert167.rows cert_r2fk

theorem congruent177 : ∀ x, x ∈ CongruentPoints177.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints177.pts cert177
theorem congruent_rank2fl : ∀ x, x ∈ Rank2Cert168.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert168.rows cert_r2fl

theorem congruent178 : ∀ x, x ∈ CongruentPoints178.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints178.pts cert178
theorem congruent_rank2fm : ∀ x, x ∈ Rank2Cert169.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert169.rows cert_r2fm

theorem congruent179 : ∀ x, x ∈ CongruentPoints179.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints179.pts cert179
theorem congruent_rank2fn : ∀ x, x ∈ Rank2Cert170.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert170.rows cert_r2fn

theorem congruent180 : ∀ x, x ∈ CongruentPoints180.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints180.pts cert180
theorem congruent_rank2fo : ∀ x, x ∈ Rank2Cert171.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert171.rows cert_r2fo

theorem congruent181 : ∀ x, x ∈ CongruentPoints181.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints181.pts cert181
theorem congruent_rank2fp : ∀ x, x ∈ Rank2Cert172.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert172.rows cert_r2fp

theorem congruent182 : ∀ x, x ∈ CongruentPoints182.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints182.pts cert182
theorem congruent_rank2fq : ∀ x, x ∈ Rank2Cert173.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert173.rows cert_r2fq

theorem congruent183 : ∀ x, x ∈ CongruentPoints183.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints183.pts cert183
theorem congruent_rank2fr : ∀ x, x ∈ Rank2Cert174.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert174.rows cert_r2fr

theorem congruent184 : ∀ x, x ∈ CongruentPoints184.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints184.pts cert184
theorem congruent_rank2fs : ∀ x, x ∈ Rank2Cert175.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert175.rows cert_r2fs

theorem congruent185 : ∀ x, x ∈ CongruentPoints185.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints185.pts cert185
theorem congruent_rank2ft : ∀ x, x ∈ Rank2Cert176.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert176.rows cert_r2ft

theorem congruent186 : ∀ x, x ∈ CongruentPoints186.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints186.pts cert186
theorem congruent_rank2fu : ∀ x, x ∈ Rank2Cert177.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert177.rows cert_r2fu

theorem congruent187 : ∀ x, x ∈ CongruentPoints187.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints187.pts cert187
theorem congruent_rank2fv : ∀ x, x ∈ Rank2Cert178.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert178.rows cert_r2fv

theorem congruent188 : ∀ x, x ∈ CongruentPoints188.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints188.pts cert188
theorem congruent_rank2fw : ∀ x, x ∈ Rank2Cert179.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert179.rows cert_r2fw

theorem congruent189 : ∀ x, x ∈ CongruentPoints189.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints189.pts cert189
theorem congruent_rank2fx : ∀ x, x ∈ Rank2Cert180.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert180.rows cert_r2fx

theorem congruent190 : ∀ x, x ∈ CongruentPoints190.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints190.pts cert190
theorem congruent_rank2fy : ∀ x, x ∈ Rank2Cert181.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert181.rows cert_r2fy

theorem congruent191 : ∀ x, x ∈ CongruentPoints191.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints191.pts cert191
theorem congruent_rank2fz : ∀ x, x ∈ Rank2Cert182.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert182.rows cert_r2fz

theorem congruent192 : ∀ x, x ∈ CongruentPoints192.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints192.pts cert192
theorem congruent_rank2ga : ∀ x, x ∈ Rank2Cert183.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert183.rows cert_r2ga

theorem congruent193 : ∀ x, x ∈ CongruentPoints193.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints193.pts cert193
theorem congruent_rank2gb : ∀ x, x ∈ Rank2Cert184.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert184.rows cert_r2gb

theorem congruent194 : ∀ x, x ∈ CongruentPoints194.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints194.pts cert194
theorem congruent_rank2gc : ∀ x, x ∈ Rank2Cert185.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert185.rows cert_r2gc

theorem congruent195 : ∀ x, x ∈ CongruentPoints195.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints195.pts cert195
theorem congruent_rank2gd : ∀ x, x ∈ Rank2Cert186.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert186.rows cert_r2gd

theorem congruent196 : ∀ x, x ∈ CongruentPoints196.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints196.pts cert196
theorem congruent_rank2ge : ∀ x, x ∈ Rank2Cert187.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert187.rows cert_r2ge

theorem congruent197 : ∀ x, x ∈ CongruentPoints197.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints197.pts cert197
theorem congruent_rank2gf : ∀ x, x ∈ Rank2Cert188.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert188.rows cert_r2gf

theorem congruent198 : ∀ x, x ∈ CongruentPoints198.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints198.pts cert198
theorem congruent_rank2gg : ∀ x, x ∈ Rank2Cert189.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert189.rows cert_r2gg

theorem congruent199 : ∀ x, x ∈ CongruentPoints199.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints199.pts cert199
theorem congruent_rank2gh : ∀ x, x ∈ Rank2Cert190.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert190.rows cert_r2gh

theorem congruent200 : ∀ x, x ∈ CongruentPoints200.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints200.pts cert200
theorem congruent_rank2gi : ∀ x, x ∈ Rank2Cert191.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert191.rows cert_r2gi

theorem congruent201 : ∀ x, x ∈ CongruentPoints201.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints201.pts cert201
theorem congruent_rank2gj : ∀ x, x ∈ Rank2Cert192.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert192.rows cert_r2gj

theorem congruent202 : ∀ x, x ∈ CongruentPoints202.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints202.pts cert202
theorem congruent_rank2gk : ∀ x, x ∈ Rank2Cert193.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert193.rows cert_r2gk

theorem congruent203 : ∀ x, x ∈ CongruentPoints203.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints203.pts cert203
theorem congruent_rank2gl : ∀ x, x ∈ Rank2Cert194.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert194.rows cert_r2gl

theorem congruent204 : ∀ x, x ∈ CongruentPoints204.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints204.pts cert204
theorem congruent_rank2gm : ∀ x, x ∈ Rank2Cert195.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert195.rows cert_r2gm

theorem congruent205 : ∀ x, x ∈ CongruentPoints205.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints205.pts cert205
theorem congruent_rank2gn : ∀ x, x ∈ Rank2Cert196.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert196.rows cert_r2gn

theorem congruent206 : ∀ x, x ∈ CongruentPoints206.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints206.pts cert206
theorem congruent_rank2go : ∀ x, x ∈ Rank2Cert197.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert197.rows cert_r2go

theorem congruent207 : ∀ x, x ∈ CongruentPoints207.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints207.pts cert207
theorem congruent_rank2gp : ∀ x, x ∈ Rank2Cert198.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert198.rows cert_r2gp

theorem congruent208 : ∀ x, x ∈ CongruentPoints208.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints208.pts cert208
theorem congruent_rank2gq : ∀ x, x ∈ Rank2Cert199.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert199.rows cert_r2gq

theorem congruent209 : ∀ x, x ∈ CongruentPoints209.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints209.pts cert209
theorem congruent_rank2gr : ∀ x, x ∈ Rank2Cert200.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert200.rows cert_r2gr

theorem congruent210 : ∀ x, x ∈ CongruentPoints210.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints210.pts cert210
theorem congruent_rank2gs : ∀ x, x ∈ Rank2Cert201.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert201.rows cert_r2gs

theorem congruent211 : ∀ x, x ∈ CongruentPoints211.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints211.pts cert211
theorem congruent_rank2gt : ∀ x, x ∈ Rank2Cert202.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert202.rows cert_r2gt

theorem congruent212 : ∀ x, x ∈ CongruentPoints212.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints212.pts cert212
theorem congruent_rank2gu : ∀ x, x ∈ Rank2Cert203.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert203.rows cert_r2gu

theorem congruent213 : ∀ x, x ∈ CongruentPoints213.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints213.pts cert213
theorem congruent_rank2gv : ∀ x, x ∈ Rank2Cert204.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert204.rows cert_r2gv

theorem congruent214 : ∀ x, x ∈ CongruentPoints214.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints214.pts cert214
theorem congruent_rank2gw : ∀ x, x ∈ Rank2Cert205.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert205.rows cert_r2gw

theorem congruent215 : ∀ x, x ∈ CongruentPoints215.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints215.pts cert215
theorem congruent_rank2gx : ∀ x, x ∈ Rank2Cert206.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert206.rows cert_r2gx

theorem congruent216 : ∀ x, x ∈ CongruentPoints216.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints216.pts cert216
theorem congruent_rank2gy : ∀ x, x ∈ Rank2Cert207.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert207.rows cert_r2gy

theorem congruent217 : ∀ x, x ∈ CongruentPoints217.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints217.pts cert217
theorem congruent_rank2gz : ∀ x, x ∈ Rank2Cert208.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert208.rows cert_r2gz

theorem congruent218 : ∀ x, x ∈ CongruentPoints218.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints218.pts cert218
theorem congruent_rank2ha : ∀ x, x ∈ Rank2Cert209.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert209.rows cert_r2ha

theorem congruent219 : ∀ x, x ∈ CongruentPoints219.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints219.pts cert219
theorem congruent_rank2hb : ∀ x, x ∈ Rank2Cert210.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert210.rows cert_r2hb

theorem congruent220 : ∀ x, x ∈ CongruentPoints220.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints220.pts cert220
theorem congruent_rank2hc : ∀ x, x ∈ Rank2Cert211.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert211.rows cert_r2hc

theorem congruent221 : ∀ x, x ∈ CongruentPoints221.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints221.pts cert221
theorem congruent_rank2hd : ∀ x, x ∈ Rank2Cert212.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert212.rows cert_r2hd

theorem congruent222 : ∀ x, x ∈ CongruentPoints222.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints222.pts cert222
theorem congruent_rank2he : ∀ x, x ∈ Rank2Cert213.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert213.rows cert_r2he

theorem congruent223 : ∀ x, x ∈ CongruentPoints223.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints223.pts cert223
theorem congruent_rank2hf : ∀ x, x ∈ Rank2Cert214.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert214.rows cert_r2hf

theorem congruent224 : ∀ x, x ∈ CongruentPoints224.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints224.pts cert224
theorem congruent_rank2hg : ∀ x, x ∈ Rank2Cert215.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert215.rows cert_r2hg

theorem congruent225 : ∀ x, x ∈ CongruentPoints225.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints225.pts cert225
theorem congruent_rank2hh : ∀ x, x ∈ Rank2Cert216.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert216.rows cert_r2hh

theorem congruent226 : ∀ x, x ∈ CongruentPoints226.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints226.pts cert226
theorem congruent_rank2hi : ∀ x, x ∈ Rank2Cert217.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert217.rows cert_r2hi

theorem congruent227 : ∀ x, x ∈ CongruentPoints227.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints227.pts cert227
theorem congruent_rank2hj : ∀ x, x ∈ Rank2Cert218.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert218.rows cert_r2hj

theorem congruent228 : ∀ x, x ∈ CongruentPoints228.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints228.pts cert228
theorem congruent_rank2hk : ∀ x, x ∈ Rank2Cert219.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert219.rows cert_r2hk

theorem congruent229 : ∀ x, x ∈ CongruentPoints229.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints229.pts cert229
theorem congruent_rank2hl : ∀ x, x ∈ Rank2Cert220.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert220.rows cert_r2hl

theorem congruent230 : ∀ x, x ∈ CongruentPoints230.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints230.pts cert230
theorem congruent_rank2hm : ∀ x, x ∈ Rank2Cert221.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert221.rows cert_r2hm

theorem congruent231 : ∀ x, x ∈ CongruentPoints231.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints231.pts cert231
theorem congruent_rank2hn : ∀ x, x ∈ Rank2Cert222.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert222.rows cert_r2hn

theorem congruent232 : ∀ x, x ∈ CongruentPoints232.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints232.pts cert232
theorem congruent_rank2ho : ∀ x, x ∈ Rank2Cert223.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert223.rows cert_r2ho

theorem congruent233 : ∀ x, x ∈ CongruentPoints233.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints233.pts cert233
theorem congruent_rank2hp : ∀ x, x ∈ Rank2Cert224.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert224.rows cert_r2hp

theorem congruent234 : ∀ x, x ∈ CongruentPoints234.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints234.pts cert234
theorem congruent_rank2hq : ∀ x, x ∈ Rank2Cert225.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert225.rows cert_r2hq

theorem congruent235 : ∀ x, x ∈ CongruentPoints235.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints235.pts cert235
theorem congruent_rank2hr : ∀ x, x ∈ Rank2Cert226.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert226.rows cert_r2hr

theorem congruent236 : ∀ x, x ∈ CongruentPoints236.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints236.pts cert236
theorem congruent_rank2hs : ∀ x, x ∈ Rank2Cert227.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert227.rows cert_r2hs

theorem congruent237 : ∀ x, x ∈ CongruentPoints237.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints237.pts cert237
theorem congruent_rank2ht : ∀ x, x ∈ Rank2Cert228.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert228.rows cert_r2ht

theorem congruent238 : ∀ x, x ∈ CongruentPoints238.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints238.pts cert238
theorem congruent_rank2hu : ∀ x, x ∈ Rank2Cert229.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert229.rows cert_r2hu

theorem congruent239 : ∀ x, x ∈ CongruentPoints239.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints239.pts cert239
theorem congruent_rank2hv : ∀ x, x ∈ Rank2Cert230.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert230.rows cert_r2hv

theorem congruent240 : ∀ x, x ∈ CongruentPoints240.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints240.pts cert240
theorem congruent_rank2hw : ∀ x, x ∈ Rank2Cert231.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert231.rows cert_r2hw

theorem congruent241 : ∀ x, x ∈ CongruentPoints241.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints241.pts cert241
theorem congruent_rank2hx : ∀ x, x ∈ Rank2Cert232.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert232.rows cert_r2hx

theorem congruent242 : ∀ x, x ∈ CongruentPoints242.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints242.pts cert242
theorem congruent_rank2hy : ∀ x, x ∈ Rank2Cert233.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert233.rows cert_r2hy

theorem congruent243 : ∀ x, x ∈ CongruentPoints243.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints243.pts cert243
theorem congruent_rank2hz : ∀ x, x ∈ Rank2Cert234.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert234.rows cert_r2hz

theorem congruent244 : ∀ x, x ∈ CongruentPoints244.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints244.pts cert244
theorem congruent_rank2ia : ∀ x, x ∈ Rank2Cert235.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert235.rows cert_r2ia

theorem congruent245 : ∀ x, x ∈ CongruentPoints245.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints245.pts cert245
theorem congruent_rank2ib : ∀ x, x ∈ Rank2Cert236.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert236.rows cert_r2ib

theorem congruent246 : ∀ x, x ∈ CongruentPoints246.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints246.pts cert246
theorem congruent_rank2ic : ∀ x, x ∈ Rank2Cert237.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert237.rows cert_r2ic

theorem congruent247 : ∀ x, x ∈ CongruentPoints247.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints247.pts cert247
theorem congruent_rank2id : ∀ x, x ∈ Rank2Cert238.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert238.rows cert_r2id

theorem congruent248 : ∀ x, x ∈ CongruentPoints248.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints248.pts cert248
theorem congruent_rank2ie : ∀ x, x ∈ Rank2Cert239.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert239.rows cert_r2ie

theorem congruent249 : ∀ x, x ∈ CongruentPoints249.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints249.pts cert249
theorem congruent_rank2if : ∀ x, x ∈ Rank2Cert240.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert240.rows cert_r2if

theorem congruent250 : ∀ x, x ∈ CongruentPoints250.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints250.pts cert250
theorem congruent_rank2ig : ∀ x, x ∈ Rank2Cert241.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert241.rows cert_r2ig

theorem congruent251 : ∀ x, x ∈ CongruentPoints251.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints251.pts cert251
theorem congruent_rank2ih : ∀ x, x ∈ Rank2Cert242.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert242.rows cert_r2ih

theorem congruent252 : ∀ x, x ∈ CongruentPoints252.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints252.pts cert252
theorem congruent_rank2ii : ∀ x, x ∈ Rank2Cert243.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert243.rows cert_r2ii

theorem congruent253 : ∀ x, x ∈ CongruentPoints253.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints253.pts cert253
theorem congruent_rank2ij : ∀ x, x ∈ Rank2Cert244.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert244.rows cert_r2ij

theorem congruent254 : ∀ x, x ∈ CongruentPoints254.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints254.pts cert254
theorem congruent_rank2ik : ∀ x, x ∈ Rank2Cert245.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert245.rows cert_r2ik

theorem congruent255 : ∀ x, x ∈ CongruentPoints255.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints255.pts cert255
theorem congruent_rank2il : ∀ x, x ∈ Rank2Cert246.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert246.rows cert_r2il

theorem congruent256 : ∀ x, x ∈ CongruentPoints256.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints256.pts cert256
theorem congruent_rank2im : ∀ x, x ∈ Rank2Cert247.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert247.rows cert_r2im

theorem congruent257 : ∀ x, x ∈ CongruentPoints257.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints257.pts cert257
theorem congruent_rank2in : ∀ x, x ∈ Rank2Cert248.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert248.rows cert_r2in

theorem congruent258 : ∀ x, x ∈ CongruentPoints258.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints258.pts cert258
theorem congruent_rank2io : ∀ x, x ∈ Rank2Cert249.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert249.rows cert_r2io

theorem congruent259 : ∀ x, x ∈ CongruentPoints259.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints259.pts cert259
theorem congruent_rank2ip : ∀ x, x ∈ Rank2Cert250.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert250.rows cert_r2ip

theorem congruent260 : ∀ x, x ∈ CongruentPoints260.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints260.pts cert260
theorem congruent_rank2iq : ∀ x, x ∈ Rank2Cert251.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert251.rows cert_r2iq

theorem congruent261 : ∀ x, x ∈ CongruentPoints261.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints261.pts cert261
theorem congruent_rank2ir : ∀ x, x ∈ Rank2Cert252.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert252.rows cert_r2ir

theorem congruent262 : ∀ x, x ∈ CongruentPoints262.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints262.pts cert262
theorem congruent_rank2is : ∀ x, x ∈ Rank2Cert253.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert253.rows cert_r2is

theorem congruent263 : ∀ x, x ∈ CongruentPoints263.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints263.pts cert263
theorem congruent_rank2it : ∀ x, x ∈ Rank2Cert254.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert254.rows cert_r2it

theorem congruent264 : ∀ x, x ∈ CongruentPoints264.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints264.pts cert264
theorem congruent_rank2iu : ∀ x, x ∈ Rank2Cert255.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert255.rows cert_r2iu

theorem congruent265 : ∀ x, x ∈ CongruentPoints265.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints265.pts cert265
theorem congruent_rank2iv : ∀ x, x ∈ Rank2Cert256.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert256.rows cert_r2iv

theorem congruent266 : ∀ x, x ∈ CongruentPoints266.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints266.pts cert266
theorem congruent_rank2iw : ∀ x, x ∈ Rank2Cert257.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert257.rows cert_r2iw

theorem congruent267 : ∀ x, x ∈ CongruentPoints267.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints267.pts cert267
theorem congruent_rank2ix : ∀ x, x ∈ Rank2Cert258.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert258.rows cert_r2ix

theorem congruent268 : ∀ x, x ∈ CongruentPoints268.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints268.pts cert268
theorem congruent_rank2iy : ∀ x, x ∈ Rank2Cert259.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert259.rows cert_r2iy

theorem congruent269 : ∀ x, x ∈ CongruentPoints269.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints269.pts cert269
theorem congruent_rank2iz : ∀ x, x ∈ Rank2Cert260.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert260.rows cert_r2iz

theorem congruent270 : ∀ x, x ∈ CongruentPoints270.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints270.pts cert270
theorem congruent_rank2ja : ∀ x, x ∈ Rank2Cert261.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert261.rows cert_r2ja

theorem congruent271 : ∀ x, x ∈ CongruentPoints271.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints271.pts cert271
theorem congruent_rank2jb : ∀ x, x ∈ Rank2Cert262.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert262.rows cert_r2jb

theorem congruent272 : ∀ x, x ∈ CongruentPoints272.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints272.pts cert272
theorem congruent_rank2jc : ∀ x, x ∈ Rank2Cert263.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert263.rows cert_r2jc

theorem congruent273 : ∀ x, x ∈ CongruentPoints273.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints273.pts cert273
theorem congruent_rank2jd : ∀ x, x ∈ Rank2Cert264.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert264.rows cert_r2jd

theorem congruent274 : ∀ x, x ∈ CongruentPoints274.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints274.pts cert274
theorem congruent_rank2je : ∀ x, x ∈ Rank2Cert265.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert265.rows cert_r2je

theorem congruent275 : ∀ x, x ∈ CongruentPoints275.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints275.pts cert275
theorem congruent_rank2jf : ∀ x, x ∈ Rank2Cert266.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert266.rows cert_r2jf

theorem congruent276 : ∀ x, x ∈ CongruentPoints276.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints276.pts cert276
theorem congruent_rank2jg : ∀ x, x ∈ Rank2Cert267.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert267.rows cert_r2jg

theorem congruent277 : ∀ x, x ∈ CongruentPoints277.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints277.pts cert277
theorem congruent_rank2jh : ∀ x, x ∈ Rank2Cert268.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert268.rows cert_r2jh

theorem congruent278 : ∀ x, x ∈ CongruentPoints278.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints278.pts cert278
theorem congruent_rank2ji : ∀ x, x ∈ Rank2Cert269.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert269.rows cert_r2ji

theorem congruent279 : ∀ x, x ∈ CongruentPoints279.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints279.pts cert279
theorem congruent_rank2jj : ∀ x, x ∈ Rank2Cert270.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert270.rows cert_r2jj

theorem congruent280 : ∀ x, x ∈ CongruentPoints280.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints280.pts cert280
theorem congruent_rank2jk : ∀ x, x ∈ Rank2Cert271.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert271.rows cert_r2jk

theorem congruent281 : ∀ x, x ∈ CongruentPoints281.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints281.pts cert281
theorem congruent_rank2jl : ∀ x, x ∈ Rank2Cert272.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert272.rows cert_r2jl

theorem congruent282 : ∀ x, x ∈ CongruentPoints282.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints282.pts cert282
theorem congruent_rank2jm : ∀ x, x ∈ Rank2Cert273.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert273.rows cert_r2jm

theorem congruent283 : ∀ x, x ∈ CongruentPoints283.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints283.pts cert283
theorem congruent_rank2jn : ∀ x, x ∈ Rank2Cert274.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert274.rows cert_r2jn

theorem congruent284 : ∀ x, x ∈ CongruentPoints284.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints284.pts cert284
theorem congruent_rank2jo : ∀ x, x ∈ Rank2Cert275.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert275.rows cert_r2jo

theorem congruent285 : ∀ x, x ∈ CongruentPoints285.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints285.pts cert285
theorem congruent_rank2jp : ∀ x, x ∈ Rank2Cert276.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert276.rows cert_r2jp

theorem congruent286 : ∀ x, x ∈ CongruentPoints286.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints286.pts cert286
theorem congruent_rank2jq : ∀ x, x ∈ Rank2Cert277.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert277.rows cert_r2jq

theorem congruent287 : ∀ x, x ∈ CongruentPoints287.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints287.pts cert287
theorem congruent_rank2jr : ∀ x, x ∈ Rank2Cert278.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert278.rows cert_r2jr

theorem congruent288 : ∀ x, x ∈ CongruentPoints288.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints288.pts cert288
theorem congruent_rank2js : ∀ x, x ∈ Rank2Cert279.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert279.rows cert_r2js

theorem congruent289 : ∀ x, x ∈ CongruentPoints289.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints289.pts cert289
theorem congruent_rank2jt : ∀ x, x ∈ Rank2Cert280.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert280.rows cert_r2jt

theorem congruent290 : ∀ x, x ∈ CongruentPoints290.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints290.pts cert290
theorem congruent_rank2ju : ∀ x, x ∈ Rank2Cert281.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert281.rows cert_r2ju

theorem congruent291 : ∀ x, x ∈ CongruentPoints291.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints291.pts cert291
theorem congruent_rank2jv : ∀ x, x ∈ Rank2Cert282.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert282.rows cert_r2jv

theorem congruent292 : ∀ x, x ∈ CongruentPoints292.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints292.pts cert292
theorem congruent_rank2jw : ∀ x, x ∈ Rank2Cert283.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert283.rows cert_r2jw

theorem congruent293 : ∀ x, x ∈ CongruentPoints293.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints293.pts cert293
theorem congruent_rank2jx : ∀ x, x ∈ Rank2Cert284.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert284.rows cert_r2jx

theorem congruent294 : ∀ x, x ∈ CongruentPoints294.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints294.pts cert294
theorem congruent_rank2jy : ∀ x, x ∈ Rank2Cert285.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert285.rows cert_r2jy

theorem congruent295 : ∀ x, x ∈ CongruentPoints295.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints295.pts cert295
theorem congruent_rank2jz : ∀ x, x ∈ Rank2Cert286.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert286.rows cert_r2jz

theorem congruent296 : ∀ x, x ∈ CongruentPoints296.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints296.pts cert296
theorem congruent_rank2ka : ∀ x, x ∈ Rank2Cert287.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert287.rows cert_r2ka

theorem congruent297 : ∀ x, x ∈ CongruentPoints297.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints297.pts cert297
theorem congruent_rank2kb : ∀ x, x ∈ Rank2Cert288.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert288.rows cert_r2kb

theorem congruent298 : ∀ x, x ∈ CongruentPoints298.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints298.pts cert298
theorem congruent_rank2kc : ∀ x, x ∈ Rank2Cert289.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert289.rows cert_r2kc

theorem congruent299 : ∀ x, x ∈ CongruentPoints299.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints299.pts cert299
theorem congruent_rank2kd : ∀ x, x ∈ Rank2Cert290.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert290.rows cert_r2kd

theorem congruent300 : ∀ x, x ∈ CongruentPoints300.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints300.pts cert300
theorem congruent_rank2ke : ∀ x, x ∈ Rank2Cert291.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert291.rows cert_r2ke

theorem congruent301 : ∀ x, x ∈ CongruentPoints301.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints301.pts cert301
theorem congruent_rank2kf : ∀ x, x ∈ Rank2Cert292.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert292.rows cert_r2kf

theorem congruent302 : ∀ x, x ∈ CongruentPoints302.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints302.pts cert302
theorem congruent_rank2kg : ∀ x, x ∈ Rank2Cert293.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert293.rows cert_r2kg

theorem congruent303 : ∀ x, x ∈ CongruentPoints303.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints303.pts cert303
theorem congruent_rank2kh : ∀ x, x ∈ Rank2Cert294.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert294.rows cert_r2kh

theorem congruent304 : ∀ x, x ∈ CongruentPoints304.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints304.pts cert304
theorem congruent_rank2ki : ∀ x, x ∈ Rank2Cert295.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert295.rows cert_r2ki

theorem congruent305 : ∀ x, x ∈ CongruentPoints305.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints305.pts cert305
theorem congruent_rank2kj : ∀ x, x ∈ Rank2Cert296.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert296.rows cert_r2kj

theorem congruent306 : ∀ x, x ∈ CongruentPoints306.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints306.pts cert306
theorem congruent_rank2kk : ∀ x, x ∈ Rank2Cert297.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert297.rows cert_r2kk

theorem congruent307 : ∀ x, x ∈ CongruentPoints307.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints307.pts cert307
theorem congruent_rank2kl : ∀ x, x ∈ Rank2Cert298.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert298.rows cert_r2kl

theorem congruent308 : ∀ x, x ∈ CongruentPoints308.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints308.pts cert308
theorem congruent_rank2km : ∀ x, x ∈ Rank2Cert299.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert299.rows cert_r2km

theorem congruent309 : ∀ x, x ∈ CongruentPoints309.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints309.pts cert309
theorem congruent_rank2kn : ∀ x, x ∈ Rank2Cert300.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert300.rows cert_r2kn

theorem congruent310 : ∀ x, x ∈ CongruentPoints310.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints310.pts cert310
theorem congruent_rank2ko : ∀ x, x ∈ Rank2Cert301.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert301.rows cert_r2ko

theorem congruent311 : ∀ x, x ∈ CongruentPoints311.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints311.pts cert311
theorem congruent_rank2kp : ∀ x, x ∈ Rank2Cert302.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert302.rows cert_r2kp

theorem congruent312 : ∀ x, x ∈ CongruentPoints312.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints312.pts cert312
theorem congruent_rank2kq : ∀ x, x ∈ Rank2Cert303.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert303.rows cert_r2kq

theorem congruent313 : ∀ x, x ∈ CongruentPoints313.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints313.pts cert313
theorem congruent_rank2kr : ∀ x, x ∈ Rank2Cert304.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert304.rows cert_r2kr

theorem congruent314 : ∀ x, x ∈ CongruentPoints314.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints314.pts cert314
theorem congruent_rank2ks : ∀ x, x ∈ Rank2Cert305.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert305.rows cert_r2ks

theorem congruent315 : ∀ x, x ∈ CongruentPoints315.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints315.pts cert315
theorem congruent_rank2kt : ∀ x, x ∈ Rank2Cert306.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert306.rows cert_r2kt

theorem congruent316 : ∀ x, x ∈ CongruentPoints316.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints316.pts cert316
theorem congruent_rank2ku : ∀ x, x ∈ Rank2Cert307.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert307.rows cert_r2ku

theorem congruent317 : ∀ x, x ∈ CongruentPoints317.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints317.pts cert317
theorem congruent_rank2kv : ∀ x, x ∈ Rank2Cert308.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert308.rows cert_r2kv

theorem congruent318 : ∀ x, x ∈ CongruentPoints318.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints318.pts cert318
theorem congruent_rank2kw : ∀ x, x ∈ Rank2Cert309.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert309.rows cert_r2kw

theorem congruent319 : ∀ x, x ∈ CongruentPoints319.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints319.pts cert319
theorem congruent_rank2kx : ∀ x, x ∈ Rank2Cert310.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert310.rows cert_r2kx

theorem congruent320 : ∀ x, x ∈ CongruentPoints320.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints320.pts cert320
theorem congruent_rank2ky : ∀ x, x ∈ Rank2Cert311.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert311.rows cert_r2ky

theorem congruent321 : ∀ x, x ∈ CongruentPoints321.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints321.pts cert321
theorem congruent_rank2kz : ∀ x, x ∈ Rank2Cert312.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert312.rows cert_r2kz

theorem congruent322 : ∀ x, x ∈ CongruentPoints322.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints322.pts cert322
theorem congruent_rank2la : ∀ x, x ∈ Rank2Cert313.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert313.rows cert_r2la

theorem congruent323 : ∀ x, x ∈ CongruentPoints323.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints323.pts cert323
theorem congruent_rank2lb : ∀ x, x ∈ Rank2Cert314.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert314.rows cert_r2lb

theorem congruent324 : ∀ x, x ∈ CongruentPoints324.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints324.pts cert324
theorem congruent_rank2lc : ∀ x, x ∈ Rank2Cert315.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert315.rows cert_r2lc

theorem congruent325 : ∀ x, x ∈ CongruentPoints325.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints325.pts cert325
theorem congruent_rank2ld : ∀ x, x ∈ Rank2Cert316.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert316.rows cert_r2ld

theorem congruent326 : ∀ x, x ∈ CongruentPoints326.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints326.pts cert326
theorem congruent_rank2le : ∀ x, x ∈ Rank2Cert317.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert317.rows cert_r2le

theorem congruent327 : ∀ x, x ∈ CongruentPoints327.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints327.pts cert327
theorem congruent_rank2lf : ∀ x, x ∈ Rank2Cert318.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert318.rows cert_r2lf

theorem congruent328 : ∀ x, x ∈ CongruentPoints328.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints328.pts cert328
theorem congruent_rank2lg : ∀ x, x ∈ Rank2Cert319.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert319.rows cert_r2lg

theorem congruent329 : ∀ x, x ∈ CongruentPoints329.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints329.pts cert329
theorem congruent_rank2lh : ∀ x, x ∈ Rank2Cert320.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert320.rows cert_r2lh

theorem congruent330 : ∀ x, x ∈ CongruentPoints330.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints330.pts cert330
theorem congruent_rank2li : ∀ x, x ∈ Rank2Cert321.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert321.rows cert_r2li

theorem congruent331 : ∀ x, x ∈ CongruentPoints331.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints331.pts cert331
theorem congruent_rank2lj : ∀ x, x ∈ Rank2Cert322.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert322.rows cert_r2lj

theorem congruent332 : ∀ x, x ∈ CongruentPoints332.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints332.pts cert332
theorem congruent_rank2lk : ∀ x, x ∈ Rank2Cert323.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert323.rows cert_r2lk

theorem congruent333 : ∀ x, x ∈ CongruentPoints333.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints333.pts cert333
theorem congruent_rank2ll : ∀ x, x ∈ Rank2Cert324.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert324.rows cert_r2ll

theorem congruent334 : ∀ x, x ∈ CongruentPoints334.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints334.pts cert334
theorem congruent_rank2lm : ∀ x, x ∈ Rank2Cert325.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert325.rows cert_r2lm

theorem congruent335 : ∀ x, x ∈ CongruentPoints335.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints335.pts cert335
theorem congruent_rank2ln : ∀ x, x ∈ Rank2Cert326.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert326.rows cert_r2ln

theorem congruent336 : ∀ x, x ∈ CongruentPoints336.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints336.pts cert336
theorem congruent_rank2lo : ∀ x, x ∈ Rank2Cert327.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert327.rows cert_r2lo

theorem congruent337 : ∀ x, x ∈ CongruentPoints337.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints337.pts cert337
theorem congruent_rank2lp : ∀ x, x ∈ Rank2Cert328.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert328.rows cert_r2lp

theorem congruent338 : ∀ x, x ∈ CongruentPoints338.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints338.pts cert338
theorem congruent_rank2lq : ∀ x, x ∈ Rank2Cert329.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert329.rows cert_r2lq

theorem congruent339 : ∀ x, x ∈ CongruentPoints339.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints339.pts cert339
theorem congruent_rank2lr : ∀ x, x ∈ Rank2Cert330.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert330.rows cert_r2lr

theorem congruent340 : ∀ x, x ∈ CongruentPoints340.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints340.pts cert340
theorem congruent_rank2ls : ∀ x, x ∈ Rank2Cert331.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert331.rows cert_r2ls

theorem congruent341 : ∀ x, x ∈ CongruentPoints341.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints341.pts cert341
theorem congruent_rank2lt : ∀ x, x ∈ Rank2Cert332.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert332.rows cert_r2lt

theorem congruent342 : ∀ x, x ∈ CongruentPoints342.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints342.pts cert342
theorem congruent_rank2lu : ∀ x, x ∈ Rank2Cert333.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert333.rows cert_r2lu

theorem congruent343 : ∀ x, x ∈ CongruentPoints343.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints343.pts cert343
theorem congruent_rank2lv : ∀ x, x ∈ Rank2Cert334.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert334.rows cert_r2lv

theorem congruent344 : ∀ x, x ∈ CongruentPoints344.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints344.pts cert344
theorem congruent_rank2lw : ∀ x, x ∈ Rank2Cert335.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert335.rows cert_r2lw

theorem congruent345 : ∀ x, x ∈ CongruentPoints345.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints345.pts cert345
theorem congruent_rank2lx : ∀ x, x ∈ Rank2Cert336.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert336.rows cert_r2lx

theorem congruent346 : ∀ x, x ∈ CongruentPoints346.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints346.pts cert346
theorem congruent_rank2ly : ∀ x, x ∈ Rank2Cert337.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert337.rows cert_r2ly

theorem congruent347 : ∀ x, x ∈ CongruentPoints347.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints347.pts cert347
theorem congruent_rank2lz : ∀ x, x ∈ Rank2Cert338.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert338.rows cert_r2lz

theorem congruent348 : ∀ x, x ∈ CongruentPoints348.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints348.pts cert348
theorem congruent_rank2ma : ∀ x, x ∈ Rank2Cert339.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert339.rows cert_r2ma

theorem congruent349 : ∀ x, x ∈ CongruentPoints349.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints349.pts cert349
theorem congruent_rank2mb : ∀ x, x ∈ Rank2Cert340.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert340.rows cert_r2mb

theorem congruent350 : ∀ x, x ∈ CongruentPoints350.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints350.pts cert350
theorem congruent_rank2mc : ∀ x, x ∈ Rank2Cert341.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert341.rows cert_r2mc

theorem congruent351 : ∀ x, x ∈ CongruentPoints351.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints351.pts cert351
theorem congruent_rank2md : ∀ x, x ∈ Rank2Cert342.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert342.rows cert_r2md

theorem congruent352 : ∀ x, x ∈ CongruentPoints352.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints352.pts cert352
theorem congruent_rank2me : ∀ x, x ∈ Rank2Cert343.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert343.rows cert_r2me

theorem congruent353 : ∀ x, x ∈ CongruentPoints353.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints353.pts cert353
theorem congruent_rank2mf : ∀ x, x ∈ Rank2Cert344.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert344.rows cert_r2mf

theorem congruent354 : ∀ x, x ∈ CongruentPoints354.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints354.pts cert354
theorem congruent_rank2mg : ∀ x, x ∈ Rank2Cert345.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert345.rows cert_r2mg

theorem congruent355 : ∀ x, x ∈ CongruentPoints355.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints355.pts cert355
theorem congruent_rank2mh : ∀ x, x ∈ Rank2Cert346.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert346.rows cert_r2mh

theorem congruent356 : ∀ x, x ∈ CongruentPoints356.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints356.pts cert356
theorem congruent_rank2mi : ∀ x, x ∈ Rank2Cert347.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert347.rows cert_r2mi

theorem congruent357 : ∀ x, x ∈ CongruentPoints357.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints357.pts cert357
theorem congruent_rank2mj : ∀ x, x ∈ Rank2Cert348.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert348.rows cert_r2mj

theorem congruent358 : ∀ x, x ∈ CongruentPoints358.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints358.pts cert358
theorem congruent_rank2mk : ∀ x, x ∈ Rank2Cert349.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert349.rows cert_r2mk

theorem congruent359 : ∀ x, x ∈ CongruentPoints359.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints359.pts cert359
theorem congruent_rank2ml : ∀ x, x ∈ Rank2Cert350.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert350.rows cert_r2ml

theorem congruent360 : ∀ x, x ∈ CongruentPoints360.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints360.pts cert360
theorem congruent_rank2mm : ∀ x, x ∈ Rank2Cert351.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert351.rows cert_r2mm

theorem congruent361 : ∀ x, x ∈ CongruentPoints361.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints361.pts cert361
theorem congruent_rank2mn : ∀ x, x ∈ Rank2Cert352.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert352.rows cert_r2mn

theorem congruent362 : ∀ x, x ∈ CongruentPoints362.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints362.pts cert362
theorem congruent_rank2mo : ∀ x, x ∈ Rank2Cert353.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert353.rows cert_r2mo

theorem congruent363 : ∀ x, x ∈ CongruentPoints363.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints363.pts cert363
theorem congruent_rank2mp : ∀ x, x ∈ Rank2Cert354.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert354.rows cert_r2mp

theorem congruent364 : ∀ x, x ∈ CongruentPoints364.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints364.pts cert364
theorem congruent_rank2mq : ∀ x, x ∈ Rank2Cert355.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert355.rows cert_r2mq

theorem congruent365 : ∀ x, x ∈ CongruentPoints365.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints365.pts cert365
theorem congruent_rank2mr : ∀ x, x ∈ Rank2Cert356.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert356.rows cert_r2mr

theorem congruent366 : ∀ x, x ∈ CongruentPoints366.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints366.pts cert366
theorem congruent_rank2ms : ∀ x, x ∈ Rank2Cert357.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert357.rows cert_r2ms

theorem congruent367 : ∀ x, x ∈ CongruentPoints367.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints367.pts cert367
theorem congruent_rank2mt : ∀ x, x ∈ Rank2Cert358.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert358.rows cert_r2mt

theorem congruent368 : ∀ x, x ∈ CongruentPoints368.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints368.pts cert368
theorem congruent_rank2mu : ∀ x, x ∈ Rank2Cert359.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert359.rows cert_r2mu

theorem congruent369 : ∀ x, x ∈ CongruentPoints369.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints369.pts cert369
theorem congruent_rank2mv : ∀ x, x ∈ Rank2Cert360.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert360.rows cert_r2mv

theorem congruent370 : ∀ x, x ∈ CongruentPoints370.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints370.pts cert370
theorem congruent_rank2mw : ∀ x, x ∈ Rank2Cert361.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert361.rows cert_r2mw

theorem congruent371 : ∀ x, x ∈ CongruentPoints371.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints371.pts cert371
theorem congruent_rank2mx : ∀ x, x ∈ Rank2Cert362.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert362.rows cert_r2mx

theorem congruent372 : ∀ x, x ∈ CongruentPoints372.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints372.pts cert372
theorem congruent_rank2my : ∀ x, x ∈ Rank2Cert363.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert363.rows cert_r2my

theorem congruent373 : ∀ x, x ∈ CongruentPoints373.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints373.pts cert373
theorem congruent_rank2mz : ∀ x, x ∈ Rank2Cert364.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert364.rows cert_r2mz

theorem congruent374 : ∀ x, x ∈ CongruentPoints374.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints374.pts cert374
theorem congruent_rank2na : ∀ x, x ∈ Rank2Cert365.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert365.rows cert_r2na

theorem congruent375 : ∀ x, x ∈ CongruentPoints375.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints375.pts cert375
theorem congruent_rank2nb : ∀ x, x ∈ Rank2Cert366.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert366.rows cert_r2nb

theorem congruent376 : ∀ x, x ∈ CongruentPoints376.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints376.pts cert376
theorem congruent_rank2nc : ∀ x, x ∈ Rank2Cert367.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert367.rows cert_r2nc

theorem congruent377 : ∀ x, x ∈ CongruentPoints377.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints377.pts cert377
theorem congruent_rank2nd : ∀ x, x ∈ Rank2Cert368.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert368.rows cert_r2nd

theorem congruent378 : ∀ x, x ∈ CongruentPoints378.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints378.pts cert378
theorem congruent_rank2ne : ∀ x, x ∈ Rank2Cert369.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert369.rows cert_r2ne

theorem congruent379 : ∀ x, x ∈ CongruentPoints379.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints379.pts cert379
theorem congruent_rank2nf : ∀ x, x ∈ Rank2Cert370.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert370.rows cert_r2nf

theorem congruent380 : ∀ x, x ∈ CongruentPoints380.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints380.pts cert380
theorem congruent_rank2ng : ∀ x, x ∈ Rank2Cert371.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert371.rows cert_r2ng

theorem congruent381 : ∀ x, x ∈ CongruentPoints381.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints381.pts cert381
theorem congruent_rank2nh : ∀ x, x ∈ Rank2Cert372.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert372.rows cert_r2nh

theorem congruent382 : ∀ x, x ∈ CongruentPoints382.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints382.pts cert382
theorem congruent_rank2ni : ∀ x, x ∈ Rank2Cert373.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert373.rows cert_r2ni

theorem congruent383 : ∀ x, x ∈ CongruentPoints383.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints383.pts cert383
theorem congruent_rank2nj : ∀ x, x ∈ Rank2Cert374.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert374.rows cert_r2nj

theorem congruent384 : ∀ x, x ∈ CongruentPoints384.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints384.pts cert384
theorem congruent_rank2nk : ∀ x, x ∈ Rank2Cert375.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert375.rows cert_r2nk

theorem congruent385 : ∀ x, x ∈ CongruentPoints385.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints385.pts cert385
theorem congruent_rank2nl : ∀ x, x ∈ Rank2Cert376.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert376.rows cert_r2nl

theorem congruent386 : ∀ x, x ∈ CongruentPoints386.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints386.pts cert386
theorem congruent_rank2nm : ∀ x, x ∈ Rank2Cert377.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert377.rows cert_r2nm

theorem congruent387 : ∀ x, x ∈ CongruentPoints387.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints387.pts cert387
theorem congruent_rank2nn : ∀ x, x ∈ Rank2Cert378.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert378.rows cert_r2nn

theorem congruent388 : ∀ x, x ∈ CongruentPoints388.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints388.pts cert388
theorem congruent_rank2no : ∀ x, x ∈ Rank2Cert379.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert379.rows cert_r2no

theorem congruent389 : ∀ x, x ∈ CongruentPoints389.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints389.pts cert389
theorem congruent_rank2np : ∀ x, x ∈ Rank2Cert380.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert380.rows cert_r2np

theorem congruent390 : ∀ x, x ∈ CongruentPoints390.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints390.pts cert390
theorem congruent_rank2nq : ∀ x, x ∈ Rank2Cert381.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert381.rows cert_r2nq

theorem congruent391 : ∀ x, x ∈ CongruentPoints391.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints391.pts cert391
theorem congruent_rank2nr : ∀ x, x ∈ Rank2Cert382.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert382.rows cert_r2nr

theorem congruent392 : ∀ x, x ∈ CongruentPoints392.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints392.pts cert392
theorem congruent_rank2ns : ∀ x, x ∈ Rank2Cert383.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert383.rows cert_r2ns

theorem congruent393 : ∀ x, x ∈ CongruentPoints393.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints393.pts cert393
theorem congruent_rank2nt : ∀ x, x ∈ Rank2Cert384.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert384.rows cert_r2nt

theorem congruent394 : ∀ x, x ∈ CongruentPoints394.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints394.pts cert394
theorem congruent_rank2nu : ∀ x, x ∈ Rank2Cert385.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert385.rows cert_r2nu

theorem congruent395 : ∀ x, x ∈ CongruentPoints395.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints395.pts cert395
theorem congruent_rank2nv : ∀ x, x ∈ Rank2Cert386.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert386.rows cert_r2nv

theorem congruent396 : ∀ x, x ∈ CongruentPoints396.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints396.pts cert396
theorem congruent_rank2nw : ∀ x, x ∈ Rank2Cert387.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert387.rows cert_r2nw

theorem congruent397 : ∀ x, x ∈ CongruentPoints397.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints397.pts cert397
theorem congruent_rank2nx : ∀ x, x ∈ Rank2Cert388.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert388.rows cert_r2nx

theorem congruent398 : ∀ x, x ∈ CongruentPoints398.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints398.pts cert398
theorem congruent_rank2ny : ∀ x, x ∈ Rank2Cert389.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert389.rows cert_r2ny

theorem congruent399 : ∀ x, x ∈ CongruentPoints399.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints399.pts cert399
theorem congruent_rank2nz : ∀ x, x ∈ Rank2Cert390.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert390.rows cert_r2nz

theorem congruent400 : ∀ x, x ∈ CongruentPoints400.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints400.pts cert400
theorem congruent_rank2oa : ∀ x, x ∈ Rank2Cert391.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert391.rows cert_r2oa

theorem congruent401 : ∀ x, x ∈ CongruentPoints401.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints401.pts cert401
theorem congruent_rank2ob : ∀ x, x ∈ Rank2Cert392.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert392.rows cert_r2ob

theorem congruent402 : ∀ x, x ∈ CongruentPoints402.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints402.pts cert402
theorem congruent_rank2oc : ∀ x, x ∈ Rank2Cert393.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert393.rows cert_r2oc

theorem congruent403 : ∀ x, x ∈ CongruentPoints403.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints403.pts cert403
theorem congruent_rank2od : ∀ x, x ∈ Rank2Cert394.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert394.rows cert_r2od

theorem congruent404 : ∀ x, x ∈ CongruentPoints404.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints404.pts cert404
theorem congruent_rank2oe : ∀ x, x ∈ Rank2Cert395.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert395.rows cert_r2oe

theorem congruent405 : ∀ x, x ∈ CongruentPoints405.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints405.pts cert405
theorem congruent_rank2of : ∀ x, x ∈ Rank2Cert396.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert396.rows cert_r2of

theorem congruent406 : ∀ x, x ∈ CongruentPoints406.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints406.pts cert406
theorem congruent_rank2og : ∀ x, x ∈ Rank2Cert397.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert397.rows cert_r2og

theorem congruent407 : ∀ x, x ∈ CongruentPoints407.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints407.pts cert407
theorem congruent_rank2oh : ∀ x, x ∈ Rank2Cert398.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert398.rows cert_r2oh

theorem congruent408 : ∀ x, x ∈ CongruentPoints408.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints408.pts cert408
theorem congruent_rank2oi : ∀ x, x ∈ Rank2Cert399.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert399.rows cert_r2oi

theorem congruent409 : ∀ x, x ∈ CongruentPoints409.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints409.pts cert409
theorem congruent_rank2oj : ∀ x, x ∈ Rank2Cert400.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert400.rows cert_r2oj

theorem congruent410 : ∀ x, x ∈ CongruentPoints410.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints410.pts cert410
theorem congruent_rank2ok : ∀ x, x ∈ Rank2Cert401.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert401.rows cert_r2ok

theorem congruent411 : ∀ x, x ∈ CongruentPoints411.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints411.pts cert411
theorem congruent_rank2ol : ∀ x, x ∈ Rank2Cert402.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert402.rows cert_r2ol

theorem congruent412 : ∀ x, x ∈ CongruentPoints412.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints412.pts cert412
theorem congruent_rank2om : ∀ x, x ∈ Rank2Cert403.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert403.rows cert_r2om

theorem congruent413 : ∀ x, x ∈ CongruentPoints413.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints413.pts cert413
theorem congruent_rank2on : ∀ x, x ∈ Rank2Cert404.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert404.rows cert_r2on

theorem congruent414 : ∀ x, x ∈ CongruentPoints414.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints414.pts cert414
theorem congruent_rank2oo : ∀ x, x ∈ Rank2Cert405.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert405.rows cert_r2oo

theorem congruent415 : ∀ x, x ∈ CongruentPoints415.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints415.pts cert415
theorem congruent_rank2op : ∀ x, x ∈ Rank2Cert406.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert406.rows cert_r2op

theorem congruent416 : ∀ x, x ∈ CongruentPoints416.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints416.pts cert416
theorem congruent_rank2oq : ∀ x, x ∈ Rank2Cert407.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert407.rows cert_r2oq

theorem congruent417 : ∀ x, x ∈ CongruentPoints417.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints417.pts cert417
theorem congruent_rank2or : ∀ x, x ∈ Rank2Cert408.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert408.rows cert_r2or

theorem congruent418 : ∀ x, x ∈ CongruentPoints418.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints418.pts cert418
theorem congruent_rank2os : ∀ x, x ∈ Rank2Cert409.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert409.rows cert_r2os

theorem congruent419 : ∀ x, x ∈ CongruentPoints419.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints419.pts cert419
theorem congruent_rank2ot : ∀ x, x ∈ Rank2Cert410.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert410.rows cert_r2ot

theorem congruent420 : ∀ x, x ∈ CongruentPoints420.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints420.pts cert420
theorem congruent_rank2ou : ∀ x, x ∈ Rank2Cert411.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert411.rows cert_r2ou

theorem congruent421 : ∀ x, x ∈ CongruentPoints421.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints421.pts cert421
theorem congruent_rank2ov : ∀ x, x ∈ Rank2Cert412.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert412.rows cert_r2ov

theorem congruent422 : ∀ x, x ∈ CongruentPoints422.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints422.pts cert422
theorem congruent_rank2ow : ∀ x, x ∈ Rank2Cert413.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert413.rows cert_r2ow

theorem congruent423 : ∀ x, x ∈ CongruentPoints423.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints423.pts cert423
theorem congruent_rank2ox : ∀ x, x ∈ Rank2Cert414.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert414.rows cert_r2ox

theorem congruent424 : ∀ x, x ∈ CongruentPoints424.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints424.pts cert424
theorem congruent_rank2oy : ∀ x, x ∈ Rank2Cert415.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert415.rows cert_r2oy

theorem congruent425 : ∀ x, x ∈ CongruentPoints425.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints425.pts cert425
theorem congruent_rank2oz : ∀ x, x ∈ Rank2Cert416.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert416.rows cert_r2oz

theorem congruent426 : ∀ x, x ∈ CongruentPoints426.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints426.pts cert426
theorem congruent_rank2pa : ∀ x, x ∈ Rank2Cert417.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert417.rows cert_r2pa

theorem congruent427 : ∀ x, x ∈ CongruentPoints427.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints427.pts cert427
theorem congruent_rank2pb : ∀ x, x ∈ Rank2Cert418.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert418.rows cert_r2pb

theorem congruent428 : ∀ x, x ∈ CongruentPoints428.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints428.pts cert428
theorem congruent_rank2pc : ∀ x, x ∈ Rank2Cert419.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert419.rows cert_r2pc

theorem congruent429 : ∀ x, x ∈ CongruentPoints429.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints429.pts cert429
theorem congruent_rank2pd : ∀ x, x ∈ Rank2Cert420.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert420.rows cert_r2pd

theorem congruent430 : ∀ x, x ∈ CongruentPoints430.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints430.pts cert430
theorem congruent_rank2pe : ∀ x, x ∈ Rank2Cert421.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert421.rows cert_r2pe

theorem congruent431 : ∀ x, x ∈ CongruentPoints431.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints431.pts cert431
theorem congruent_rank2pf : ∀ x, x ∈ Rank2Cert422.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert422.rows cert_r2pf

theorem congruent432 : ∀ x, x ∈ CongruentPoints432.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints432.pts cert432
theorem congruent_rank2pg : ∀ x, x ∈ Rank2Cert423.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert423.rows cert_r2pg

theorem congruent433 : ∀ x, x ∈ CongruentPoints433.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints433.pts cert433
theorem congruent_rank2ph : ∀ x, x ∈ Rank2Cert424.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert424.rows cert_r2ph

theorem congruent434 : ∀ x, x ∈ CongruentPoints434.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints434.pts cert434
theorem congruent_rank2pi : ∀ x, x ∈ Rank2Cert425.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert425.rows cert_r2pi

theorem congruent435 : ∀ x, x ∈ CongruentPoints435.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints435.pts cert435
theorem congruent_rank2pj : ∀ x, x ∈ Rank2Cert426.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert426.rows cert_r2pj

theorem congruent436 : ∀ x, x ∈ CongruentPoints436.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints436.pts cert436
theorem congruent_rank2pk : ∀ x, x ∈ Rank2Cert427.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert427.rows cert_r2pk

theorem congruent437 : ∀ x, x ∈ CongruentPoints437.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints437.pts cert437
theorem congruent_rank2pl : ∀ x, x ∈ Rank2Cert428.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert428.rows cert_r2pl

theorem congruent438 : ∀ x, x ∈ CongruentPoints438.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints438.pts cert438
theorem congruent_rank2pm : ∀ x, x ∈ Rank2Cert429.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert429.rows cert_r2pm

theorem congruent439 : ∀ x, x ∈ CongruentPoints439.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints439.pts cert439
theorem congruent_rank2pn : ∀ x, x ∈ Rank2Cert430.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert430.rows cert_r2pn

theorem congruent440 : ∀ x, x ∈ CongruentPoints440.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints440.pts cert440
theorem congruent_rank2po : ∀ x, x ∈ Rank2Cert431.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert431.rows cert_r2po

theorem congruent441 : ∀ x, x ∈ CongruentPoints441.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints441.pts cert441
theorem congruent_rank2pp : ∀ x, x ∈ Rank2Cert432.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert432.rows cert_r2pp

theorem congruent442 : ∀ x, x ∈ CongruentPoints442.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints442.pts cert442
theorem congruent_rank2pq : ∀ x, x ∈ Rank2Cert433.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert433.rows cert_r2pq

theorem congruent443 : ∀ x, x ∈ CongruentPoints443.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints443.pts cert443
theorem congruent_rank2pr : ∀ x, x ∈ Rank2Cert434.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert434.rows cert_r2pr

theorem congruent444 : ∀ x, x ∈ CongruentPoints444.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints444.pts cert444
theorem congruent_rank2ps : ∀ x, x ∈ Rank2Cert435.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert435.rows cert_r2ps

theorem congruent445 : ∀ x, x ∈ CongruentPoints445.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints445.pts cert445
theorem congruent_rank2pt : ∀ x, x ∈ Rank2Cert436.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert436.rows cert_r2pt

theorem congruent446 : ∀ x, x ∈ CongruentPoints446.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints446.pts cert446
theorem congruent_rank2pu : ∀ x, x ∈ Rank2Cert437.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert437.rows cert_r2pu

theorem congruent447 : ∀ x, x ∈ CongruentPoints447.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints447.pts cert447
theorem congruent_rank2pv : ∀ x, x ∈ Rank2Cert438.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert438.rows cert_r2pv

theorem congruent448 : ∀ x, x ∈ CongruentPoints448.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints448.pts cert448
theorem congruent_rank2pw : ∀ x, x ∈ Rank2Cert439.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert439.rows cert_r2pw

theorem congruent449 : ∀ x, x ∈ CongruentPoints449.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints449.pts cert449
theorem congruent_rank2px : ∀ x, x ∈ Rank2Cert440.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert440.rows cert_r2px

theorem congruent450 : ∀ x, x ∈ CongruentPoints450.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints450.pts cert450
theorem congruent_rank2py : ∀ x, x ∈ Rank2Cert441.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert441.rows cert_r2py

theorem congruent451 : ∀ x, x ∈ CongruentPoints451.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints451.pts cert451
theorem congruent_rank2pz : ∀ x, x ∈ Rank2Cert442.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert442.rows cert_r2pz

theorem congruent452 : ∀ x, x ∈ CongruentPoints452.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints452.pts cert452
theorem congruent_rank2qa : ∀ x, x ∈ Rank2Cert443.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert443.rows cert_r2qa

theorem congruent453 : ∀ x, x ∈ CongruentPoints453.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints453.pts cert453
theorem congruent_rank2qb : ∀ x, x ∈ Rank2Cert444.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert444.rows cert_r2qb

theorem congruent454 : ∀ x, x ∈ CongruentPoints454.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints454.pts cert454
theorem congruent_rank2qc : ∀ x, x ∈ Rank2Cert445.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert445.rows cert_r2qc

theorem congruent455 : ∀ x, x ∈ CongruentPoints455.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints455.pts cert455
theorem congruent_rank2qd : ∀ x, x ∈ Rank2Cert446.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert446.rows cert_r2qd

theorem congruent456 : ∀ x, x ∈ CongruentPoints456.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints456.pts cert456
theorem congruent_rank2qe : ∀ x, x ∈ Rank2Cert447.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert447.rows cert_r2qe

theorem congruent457 : ∀ x, x ∈ CongruentPoints457.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints457.pts cert457
theorem congruent_rank2qf : ∀ x, x ∈ Rank2Cert448.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert448.rows cert_r2qf

theorem congruent458 : ∀ x, x ∈ CongruentPoints458.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints458.pts cert458
theorem congruent_rank2qg : ∀ x, x ∈ Rank2Cert449.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert449.rows cert_r2qg

theorem congruent459 : ∀ x, x ∈ CongruentPoints459.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints459.pts cert459
theorem congruent_rank2qh : ∀ x, x ∈ Rank2Cert450.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert450.rows cert_r2qh

theorem congruent460 : ∀ x, x ∈ CongruentPoints460.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints460.pts cert460
theorem congruent_rank2qi : ∀ x, x ∈ Rank2Cert451.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert451.rows cert_r2qi

theorem congruent461 : ∀ x, x ∈ CongruentPoints461.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints461.pts cert461
theorem congruent_rank2qj : ∀ x, x ∈ Rank2Cert452.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert452.rows cert_r2qj

theorem congruent462 : ∀ x, x ∈ CongruentPoints462.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints462.pts cert462
theorem congruent_rank2qk : ∀ x, x ∈ Rank2Cert453.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert453.rows cert_r2qk

theorem congruent463 : ∀ x, x ∈ CongruentPoints463.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints463.pts cert463
theorem congruent_rank2ql : ∀ x, x ∈ Rank2Cert454.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert454.rows cert_r2ql

theorem congruent464 : ∀ x, x ∈ CongruentPoints464.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints464.pts cert464
theorem congruent_rank2qm : ∀ x, x ∈ Rank2Cert455.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert455.rows cert_r2qm

theorem congruent465 : ∀ x, x ∈ CongruentPoints465.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints465.pts cert465
theorem congruent_rank2qn : ∀ x, x ∈ Rank2Cert456.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert456.rows cert_r2qn

theorem congruent466 : ∀ x, x ∈ CongruentPoints466.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints466.pts cert466
theorem congruent_rank2qo : ∀ x, x ∈ Rank2Cert457.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert457.rows cert_r2qo

theorem congruent467 : ∀ x, x ∈ CongruentPoints467.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints467.pts cert467
theorem congruent_rank2qp : ∀ x, x ∈ Rank2Cert458.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert458.rows cert_r2qp

theorem congruent468 : ∀ x, x ∈ CongruentPoints468.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints468.pts cert468
theorem congruent_rank2qq : ∀ x, x ∈ Rank2Cert459.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert459.rows cert_r2qq

theorem congruent469 : ∀ x, x ∈ CongruentPoints469.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints469.pts cert469
theorem congruent_rank2qr : ∀ x, x ∈ Rank2Cert460.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert460.rows cert_r2qr

theorem congruent470 : ∀ x, x ∈ CongruentPoints470.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints470.pts cert470
theorem congruent_rank2qs : ∀ x, x ∈ Rank2Cert461.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert461.rows cert_r2qs

theorem congruent471 : ∀ x, x ∈ CongruentPoints471.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints471.pts cert471
theorem congruent_rank2qt : ∀ x, x ∈ Rank2Cert462.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert462.rows cert_r2qt

theorem congruent472 : ∀ x, x ∈ CongruentPoints472.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints472.pts cert472
theorem congruent_rank2qu : ∀ x, x ∈ Rank2Cert463.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert463.rows cert_r2qu

theorem congruent473 : ∀ x, x ∈ CongruentPoints473.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints473.pts cert473
theorem congruent_rank2qv : ∀ x, x ∈ Rank2Cert464.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert464.rows cert_r2qv

theorem congruent474 : ∀ x, x ∈ CongruentPoints474.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints474.pts cert474
theorem congruent_rank2qw : ∀ x, x ∈ Rank2Cert465.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert465.rows cert_r2qw

theorem congruent475 : ∀ x, x ∈ CongruentPoints475.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints475.pts cert475
theorem congruent_rank2qx : ∀ x, x ∈ Rank2Cert466.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert466.rows cert_r2qx

theorem congruent476 : ∀ x, x ∈ CongruentPoints476.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints476.pts cert476
theorem congruent_rank2qy : ∀ x, x ∈ Rank2Cert467.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert467.rows cert_r2qy

theorem congruent477 : ∀ x, x ∈ CongruentPoints477.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints477.pts cert477
theorem congruent_rank2qz : ∀ x, x ∈ Rank2Cert468.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert468.rows cert_r2qz

theorem congruent478 : ∀ x, x ∈ CongruentPoints478.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints478.pts cert478
theorem congruent_rank2ra : ∀ x, x ∈ Rank2Cert469.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert469.rows cert_r2ra

theorem congruent479 : ∀ x, x ∈ CongruentPoints479.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints479.pts cert479
theorem congruent_rank2rb : ∀ x, x ∈ Rank2Cert470.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert470.rows cert_r2rb

theorem congruent480 : ∀ x, x ∈ CongruentPoints480.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints480.pts cert480
theorem congruent_rank2rc : ∀ x, x ∈ Rank2Cert471.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert471.rows cert_r2rc

theorem congruent481 : ∀ x, x ∈ CongruentPoints481.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints481.pts cert481
theorem congruent_rank2rd : ∀ x, x ∈ Rank2Cert472.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert472.rows cert_r2rd

theorem congruent482 : ∀ x, x ∈ CongruentPoints482.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints482.pts cert482
theorem congruent_rank2re : ∀ x, x ∈ Rank2Cert473.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert473.rows cert_r2re

theorem congruent483 : ∀ x, x ∈ CongruentPoints483.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints483.pts cert483
theorem congruent_rank2rf : ∀ x, x ∈ Rank2Cert474.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert474.rows cert_r2rf

theorem congruent484 : ∀ x, x ∈ CongruentPoints484.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints484.pts cert484
theorem congruent_rank2rg : ∀ x, x ∈ Rank2Cert475.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert475.rows cert_r2rg

theorem congruent485 : ∀ x, x ∈ CongruentPoints485.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints485.pts cert485
theorem congruent_rank2rh : ∀ x, x ∈ Rank2Cert476.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert476.rows cert_r2rh

theorem congruent486 : ∀ x, x ∈ CongruentPoints486.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints486.pts cert486
theorem congruent_rank2ri : ∀ x, x ∈ Rank2Cert477.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert477.rows cert_r2ri

theorem congruent487 : ∀ x, x ∈ CongruentPoints487.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints487.pts cert487
theorem congruent_rank2rj : ∀ x, x ∈ Rank2Cert478.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert478.rows cert_r2rj

theorem congruent488 : ∀ x, x ∈ CongruentPoints488.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints488.pts cert488
theorem congruent_rank2rk : ∀ x, x ∈ Rank2Cert479.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert479.rows cert_r2rk

theorem congruent489 : ∀ x, x ∈ CongruentPoints489.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints489.pts cert489
theorem congruent_rank2rl : ∀ x, x ∈ Rank2Cert480.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert480.rows cert_r2rl

theorem congruent490 : ∀ x, x ∈ CongruentPoints490.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints490.pts cert490
theorem congruent_rank2rm : ∀ x, x ∈ Rank2Cert481.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert481.rows cert_r2rm

theorem congruent491 : ∀ x, x ∈ CongruentPoints491.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints491.pts cert491
theorem congruent_rank2rn : ∀ x, x ∈ Rank2Cert482.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert482.rows cert_r2rn

theorem congruent492 : ∀ x, x ∈ CongruentPoints492.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints492.pts cert492
theorem congruent_rank2ro : ∀ x, x ∈ Rank2Cert483.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert483.rows cert_r2ro

theorem congruent493 : ∀ x, x ∈ CongruentPoints493.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints493.pts cert493
theorem congruent_rank2rp : ∀ x, x ∈ Rank2Cert484.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert484.rows cert_r2rp

theorem congruent494 : ∀ x, x ∈ CongruentPoints494.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints494.pts cert494
theorem congruent_rank2rq : ∀ x, x ∈ Rank2Cert485.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert485.rows cert_r2rq

theorem congruent495 : ∀ x, x ∈ CongruentPoints495.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints495.pts cert495
theorem congruent_rank2rr : ∀ x, x ∈ Rank2Cert486.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert486.rows cert_r2rr

theorem congruent496 : ∀ x, x ∈ CongruentPoints496.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints496.pts cert496
theorem congruent_rank2rs : ∀ x, x ∈ Rank2Cert487.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert487.rows cert_r2rs

theorem congruent497 : ∀ x, x ∈ CongruentPoints497.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints497.pts cert497
theorem congruent_rank2rt : ∀ x, x ∈ Rank2Cert488.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert488.rows cert_r2rt

theorem congruent498 : ∀ x, x ∈ CongruentPoints498.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints498.pts cert498
theorem congruent_rank2ru : ∀ x, x ∈ Rank2Cert489.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert489.rows cert_r2ru

theorem congruent499 : ∀ x, x ∈ CongruentPoints499.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints499.pts cert499
theorem congruent_rank2rv : ∀ x, x ∈ Rank2Cert490.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert490.rows cert_r2rv

theorem congruent500 : ∀ x, x ∈ CongruentPoints500.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints500.pts cert500
theorem congruent_rank2rw : ∀ x, x ∈ Rank2Cert491.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert491.rows cert_r2rw

theorem congruent501 : ∀ x, x ∈ CongruentPoints501.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints501.pts cert501
theorem congruent_rank2rx : ∀ x, x ∈ Rank2Cert492.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert492.rows cert_r2rx

theorem congruent502 : ∀ x, x ∈ CongruentPoints502.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints502.pts cert502
theorem congruent_rank2ry : ∀ x, x ∈ Rank2Cert493.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert493.rows cert_r2ry

theorem congruent503 : ∀ x, x ∈ CongruentPoints503.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints503.pts cert503
theorem congruent_rank2rz : ∀ x, x ∈ Rank2Cert494.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert494.rows cert_r2rz

theorem congruent504 : ∀ x, x ∈ CongruentPoints504.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints504.pts cert504
theorem congruent_rank2sa : ∀ x, x ∈ Rank2Cert495.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert495.rows cert_r2sa

theorem congruent505 : ∀ x, x ∈ CongruentPoints505.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints505.pts cert505
theorem congruent_rank2sb : ∀ x, x ∈ Rank2Cert496.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert496.rows cert_r2sb

theorem congruent506 : ∀ x, x ∈ CongruentPoints506.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints506.pts cert506
theorem congruent_rank2sc : ∀ x, x ∈ Rank2Cert497.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert497.rows cert_r2sc

theorem congruent507 : ∀ x, x ∈ CongruentPoints507.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints507.pts cert507
theorem congruent_rank2sd : ∀ x, x ∈ Rank2Cert498.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert498.rows cert_r2sd

theorem congruent508 : ∀ x, x ∈ CongruentPoints508.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints508.pts cert508
theorem congruent_rank2se : ∀ x, x ∈ Rank2Cert499.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert499.rows cert_r2se

theorem congruent509 : ∀ x, x ∈ CongruentPoints509.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints509.pts cert509
theorem congruent_rank2sf : ∀ x, x ∈ Rank2Cert500.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert500.rows cert_r2sf

theorem congruent510 : ∀ x, x ∈ CongruentPoints510.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints510.pts cert510
theorem congruent_rank2sg : ∀ x, x ∈ Rank2Cert501.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert501.rows cert_r2sg

theorem congruent511 : ∀ x, x ∈ CongruentPoints511.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints511.pts cert511
theorem congruent_rank2sh : ∀ x, x ∈ Rank2Cert502.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert502.rows cert_r2sh

theorem congruent512 : ∀ x, x ∈ CongruentPoints512.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints512.pts cert512
theorem congruent_rank2si : ∀ x, x ∈ Rank2Cert503.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert503.rows cert_r2si

theorem congruent513 : ∀ x, x ∈ CongruentPoints513.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints513.pts cert513
theorem congruent_rank2sj : ∀ x, x ∈ Rank2Cert504.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert504.rows cert_r2sj

theorem congruent514 : ∀ x, x ∈ CongruentPoints514.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints514.pts cert514
theorem congruent_rank2sk : ∀ x, x ∈ Rank2Cert505.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert505.rows cert_r2sk

theorem congruent515 : ∀ x, x ∈ CongruentPoints515.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints515.pts cert515
theorem congruent_rank2sl : ∀ x, x ∈ Rank2Cert506.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert506.rows cert_r2sl

theorem congruent516 : ∀ x, x ∈ CongruentPoints516.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints516.pts cert516
theorem congruent_rank2sm : ∀ x, x ∈ Rank2Cert507.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert507.rows cert_r2sm

theorem congruent517 : ∀ x, x ∈ CongruentPoints517.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints517.pts cert517
theorem congruent_rank2sn : ∀ x, x ∈ Rank2Cert508.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert508.rows cert_r2sn

theorem congruent518 : ∀ x, x ∈ CongruentPoints518.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints518.pts cert518
theorem congruent_rank2so : ∀ x, x ∈ Rank2Cert509.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert509.rows cert_r2so

theorem congruent519 : ∀ x, x ∈ CongruentPoints519.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints519.pts cert519
theorem congruent_rank2sp : ∀ x, x ∈ Rank2Cert510.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert510.rows cert_r2sp

theorem congruent520 : ∀ x, x ∈ CongruentPoints520.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints520.pts cert520
theorem congruent_rank2sq : ∀ x, x ∈ Rank2Cert511.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert511.rows cert_r2sq

theorem congruent521 : ∀ x, x ∈ CongruentPoints521.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints521.pts cert521
theorem congruent_rank2sr : ∀ x, x ∈ Rank2Cert512.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert512.rows cert_r2sr

theorem congruent522 : ∀ x, x ∈ CongruentPoints522.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints522.pts cert522
theorem congruent_rank2ss : ∀ x, x ∈ Rank2Cert513.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert513.rows cert_r2ss

theorem congruent523 : ∀ x, x ∈ CongruentPoints523.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints523.pts cert523
theorem congruent_rank2st : ∀ x, x ∈ Rank2Cert514.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert514.rows cert_r2st

theorem congruent524 : ∀ x, x ∈ CongruentPoints524.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints524.pts cert524
theorem congruent_rank2su : ∀ x, x ∈ Rank2Cert515.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert515.rows cert_r2su

theorem congruent525 : ∀ x, x ∈ CongruentPoints525.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints525.pts cert525
theorem congruent_rank2sv : ∀ x, x ∈ Rank2Cert516.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert516.rows cert_r2sv

theorem congruent526 : ∀ x, x ∈ CongruentPoints526.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints526.pts cert526
theorem congruent_rank2sw : ∀ x, x ∈ Rank2Cert517.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert517.rows cert_r2sw

theorem congruent527 : ∀ x, x ∈ CongruentPoints527.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints527.pts cert527
theorem congruent_rank2sx : ∀ x, x ∈ Rank2Cert518.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert518.rows cert_r2sx

theorem congruent528 : ∀ x, x ∈ CongruentPoints528.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints528.pts cert528
theorem congruent_rank2sy : ∀ x, x ∈ Rank2Cert519.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert519.rows cert_r2sy

theorem congruent529 : ∀ x, x ∈ CongruentPoints529.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints529.pts cert529
theorem congruent_rank2sz : ∀ x, x ∈ Rank2Cert520.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert520.rows cert_r2sz

theorem congruent530 : ∀ x, x ∈ CongruentPoints530.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints530.pts cert530
theorem congruent_rank2ta : ∀ x, x ∈ Rank2Cert521.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert521.rows cert_r2ta

theorem congruent531 : ∀ x, x ∈ CongruentPoints531.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints531.pts cert531
theorem congruent_rank2tb : ∀ x, x ∈ Rank2Cert522.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert522.rows cert_r2tb

theorem congruent532 : ∀ x, x ∈ CongruentPoints532.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints532.pts cert532
theorem congruent_rank2tc : ∀ x, x ∈ Rank2Cert523.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert523.rows cert_r2tc

theorem congruent533 : ∀ x, x ∈ CongruentPoints533.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints533.pts cert533
theorem congruent_rank2td : ∀ x, x ∈ Rank2Cert524.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert524.rows cert_r2td

theorem congruent534 : ∀ x, x ∈ CongruentPoints534.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints534.pts cert534
theorem congruent_rank2te : ∀ x, x ∈ Rank2Cert525.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert525.rows cert_r2te

theorem congruent535 : ∀ x, x ∈ CongruentPoints535.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints535.pts cert535
theorem congruent_rank2tf : ∀ x, x ∈ Rank2Cert526.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert526.rows cert_r2tf

theorem congruent536 : ∀ x, x ∈ CongruentPoints536.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints536.pts cert536
theorem congruent_rank2tg : ∀ x, x ∈ Rank2Cert527.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert527.rows cert_r2tg

theorem congruent537 : ∀ x, x ∈ CongruentPoints537.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints537.pts cert537
theorem congruent_rank2th : ∀ x, x ∈ Rank2Cert528.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert528.rows cert_r2th

theorem congruent538 : ∀ x, x ∈ CongruentPoints538.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints538.pts cert538
theorem congruent_rank2ti : ∀ x, x ∈ Rank2Cert529.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert529.rows cert_r2ti

theorem congruent539 : ∀ x, x ∈ CongruentPoints539.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints539.pts cert539
theorem congruent_rank2tj : ∀ x, x ∈ Rank2Cert530.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert530.rows cert_r2tj

theorem congruent540 : ∀ x, x ∈ CongruentPoints540.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints540.pts cert540
theorem congruent_rank2tk : ∀ x, x ∈ Rank2Cert531.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert531.rows cert_r2tk

theorem congruent541 : ∀ x, x ∈ CongruentPoints541.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints541.pts cert541
theorem congruent_rank2tl : ∀ x, x ∈ Rank2Cert532.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert532.rows cert_r2tl

theorem congruent542 : ∀ x, x ∈ CongruentPoints542.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints542.pts cert542
theorem congruent_rank2tm : ∀ x, x ∈ Rank2Cert533.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert533.rows cert_r2tm

theorem congruent543 : ∀ x, x ∈ CongruentPoints543.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints543.pts cert543
theorem congruent_rank2tn : ∀ x, x ∈ Rank2Cert534.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert534.rows cert_r2tn

theorem congruent544 : ∀ x, x ∈ CongruentPoints544.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints544.pts cert544
theorem congruent_rank2to : ∀ x, x ∈ Rank2Cert535.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert535.rows cert_r2to

theorem congruent545 : ∀ x, x ∈ CongruentPoints545.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints545.pts cert545
theorem congruent_rank2tp : ∀ x, x ∈ Rank2Cert536.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert536.rows cert_r2tp

theorem congruent546 : ∀ x, x ∈ CongruentPoints546.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints546.pts cert546
theorem congruent_rank2tq : ∀ x, x ∈ Rank2Cert537.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert537.rows cert_r2tq

theorem congruent547 : ∀ x, x ∈ CongruentPoints547.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints547.pts cert547
theorem congruent_rank2tr : ∀ x, x ∈ Rank2Cert538.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert538.rows cert_r2tr

theorem congruent548 : ∀ x, x ∈ CongruentPoints548.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints548.pts cert548
theorem congruent_rank2ts : ∀ x, x ∈ Rank2Cert539.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert539.rows cert_r2ts

theorem congruent549 : ∀ x, x ∈ CongruentPoints549.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints549.pts cert549
theorem congruent_rank2tt : ∀ x, x ∈ Rank2Cert540.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert540.rows cert_r2tt

theorem congruent550 : ∀ x, x ∈ CongruentPoints550.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints550.pts cert550
theorem congruent_rank2tu : ∀ x, x ∈ Rank2Cert541.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert541.rows cert_r2tu

theorem congruent551 : ∀ x, x ∈ CongruentPoints551.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints551.pts cert551
theorem congruent_rank2tv : ∀ x, x ∈ Rank2Cert542.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert542.rows cert_r2tv

theorem congruent552 : ∀ x, x ∈ CongruentPoints552.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints552.pts cert552
theorem congruent_rank2tw : ∀ x, x ∈ Rank2Cert543.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert543.rows cert_r2tw

theorem congruent553 : ∀ x, x ∈ CongruentPoints553.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints553.pts cert553
theorem congruent_rank2tx : ∀ x, x ∈ Rank2Cert544.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert544.rows cert_r2tx

theorem congruent554 : ∀ x, x ∈ CongruentPoints554.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints554.pts cert554
theorem congruent_rank2ty : ∀ x, x ∈ Rank2Cert545.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert545.rows cert_r2ty

theorem congruent555 : ∀ x, x ∈ CongruentPoints555.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints555.pts cert555
theorem congruent_rank2tz : ∀ x, x ∈ Rank2Cert546.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert546.rows cert_r2tz

theorem congruent556 : ∀ x, x ∈ CongruentPoints556.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints556.pts cert556
theorem congruent_rank2ua : ∀ x, x ∈ Rank2Cert547.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert547.rows cert_r2ua

theorem congruent557 : ∀ x, x ∈ CongruentPoints557.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints557.pts cert557
theorem congruent_rank2ub : ∀ x, x ∈ Rank2Cert548.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert548.rows cert_r2ub

theorem congruent558 : ∀ x, x ∈ CongruentPoints558.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints558.pts cert558
theorem congruent_rank2uc : ∀ x, x ∈ Rank2Cert549.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert549.rows cert_r2uc

theorem congruent559 : ∀ x, x ∈ CongruentPoints559.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints559.pts cert559
theorem congruent_rank2ud : ∀ x, x ∈ Rank2Cert550.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert550.rows cert_r2ud

theorem congruent560 : ∀ x, x ∈ CongruentPoints560.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints560.pts cert560
theorem congruent_rank2ue : ∀ x, x ∈ Rank2Cert551.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert551.rows cert_r2ue

theorem congruent561 : ∀ x, x ∈ CongruentPoints561.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints561.pts cert561
theorem congruent_rank2uf : ∀ x, x ∈ Rank2Cert552.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert552.rows cert_r2uf

theorem congruent562 : ∀ x, x ∈ CongruentPoints562.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints562.pts cert562
theorem congruent_rank2ug : ∀ x, x ∈ Rank2Cert553.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert553.rows cert_r2ug

theorem congruent563 : ∀ x, x ∈ CongruentPoints563.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints563.pts cert563
theorem congruent_rank2uh : ∀ x, x ∈ Rank2Cert554.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert554.rows cert_r2uh

theorem congruent564 : ∀ x, x ∈ CongruentPoints564.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints564.pts cert564
theorem congruent_rank2ui : ∀ x, x ∈ Rank2Cert555.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert555.rows cert_r2ui

theorem congruent565 : ∀ x, x ∈ CongruentPoints565.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints565.pts cert565
theorem congruent_rank2uj : ∀ x, x ∈ Rank2Cert556.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert556.rows cert_r2uj

theorem congruent566 : ∀ x, x ∈ CongruentPoints566.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints566.pts cert566
theorem congruent_rank2uk : ∀ x, x ∈ Rank2Cert557.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert557.rows cert_r2uk

theorem congruent567 : ∀ x, x ∈ CongruentPoints567.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints567.pts cert567
theorem congruent_rank2ul : ∀ x, x ∈ Rank2Cert558.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert558.rows cert_r2ul

theorem congruent568 : ∀ x, x ∈ CongruentPoints568.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints568.pts cert568
theorem congruent_rank2um : ∀ x, x ∈ Rank2Cert559.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert559.rows cert_r2um

theorem congruent569 : ∀ x, x ∈ CongruentPoints569.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints569.pts cert569
theorem congruent_rank2un : ∀ x, x ∈ Rank2Cert560.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert560.rows cert_r2un

theorem congruent570 : ∀ x, x ∈ CongruentPoints570.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints570.pts cert570
theorem congruent_rank2uo : ∀ x, x ∈ Rank2Cert561.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert561.rows cert_r2uo

theorem congruent571 : ∀ x, x ∈ CongruentPoints571.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints571.pts cert571
theorem congruent_rank2up : ∀ x, x ∈ Rank2Cert562.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert562.rows cert_r2up

theorem congruent572 : ∀ x, x ∈ CongruentPoints572.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints572.pts cert572
theorem congruent_rank2uq : ∀ x, x ∈ Rank2Cert563.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert563.rows cert_r2uq

theorem congruent573 : ∀ x, x ∈ CongruentPoints573.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints573.pts cert573
theorem congruent_rank2ur : ∀ x, x ∈ Rank2Cert564.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert564.rows cert_r2ur

theorem congruent574 : ∀ x, x ∈ CongruentPoints574.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints574.pts cert574
theorem congruent_rank2us : ∀ x, x ∈ Rank2Cert565.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert565.rows cert_r2us

theorem congruent575 : ∀ x, x ∈ CongruentPoints575.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints575.pts cert575
theorem congruent_rank2ut : ∀ x, x ∈ Rank2Cert566.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert566.rows cert_r2ut

theorem congruent576 : ∀ x, x ∈ CongruentPoints576.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints576.pts cert576
theorem congruent_rank2uu : ∀ x, x ∈ Rank2Cert567.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert567.rows cert_r2uu

theorem congruent577 : ∀ x, x ∈ CongruentPoints577.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints577.pts cert577
theorem congruent_rank2uv : ∀ x, x ∈ Rank2Cert568.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert568.rows cert_r2uv

theorem congruent578 : ∀ x, x ∈ CongruentPoints578.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints578.pts cert578
theorem congruent_rank2uw : ∀ x, x ∈ Rank2Cert569.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert569.rows cert_r2uw

theorem congruent579 : ∀ x, x ∈ CongruentPoints579.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints579.pts cert579
theorem congruent_rank2ux : ∀ x, x ∈ Rank2Cert570.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert570.rows cert_r2ux

theorem congruent580 : ∀ x, x ∈ CongruentPoints580.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints580.pts cert580
theorem congruent_rank2uy : ∀ x, x ∈ Rank2Cert571.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert571.rows cert_r2uy

theorem congruent581 : ∀ x, x ∈ CongruentPoints581.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints581.pts cert581
theorem congruent_rank2uz : ∀ x, x ∈ Rank2Cert572.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert572.rows cert_r2uz

theorem congruent582 : ∀ x, x ∈ CongruentPoints582.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints582.pts cert582
theorem congruent_rank2va : ∀ x, x ∈ Rank2Cert573.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert573.rows cert_r2va

theorem congruent583 : ∀ x, x ∈ CongruentPoints583.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints583.pts cert583
theorem congruent_rank2vb : ∀ x, x ∈ Rank2Cert574.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert574.rows cert_r2vb

theorem congruent584 : ∀ x, x ∈ CongruentPoints584.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints584.pts cert584
theorem congruent_rank2vc : ∀ x, x ∈ Rank2Cert575.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert575.rows cert_r2vc

theorem congruent585 : ∀ x, x ∈ CongruentPoints585.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints585.pts cert585
theorem congruent_rank2vd : ∀ x, x ∈ Rank2Cert576.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert576.rows cert_r2vd

theorem congruent586 : ∀ x, x ∈ CongruentPoints586.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints586.pts cert586
theorem congruent_rank2ve : ∀ x, x ∈ Rank2Cert577.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert577.rows cert_r2ve

theorem congruent587 : ∀ x, x ∈ CongruentPoints587.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints587.pts cert587
theorem congruent_rank2vf : ∀ x, x ∈ Rank2Cert578.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert578.rows cert_r2vf

theorem congruent588 : ∀ x, x ∈ CongruentPoints588.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints588.pts cert588
theorem congruent_rank2vg : ∀ x, x ∈ Rank2Cert579.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert579.rows cert_r2vg

theorem congruent589 : ∀ x, x ∈ CongruentPoints589.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints589.pts cert589
theorem congruent_rank2vh : ∀ x, x ∈ Rank2Cert580.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert580.rows cert_r2vh

theorem congruent590 : ∀ x, x ∈ CongruentPoints590.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints590.pts cert590
theorem congruent_rank2vi : ∀ x, x ∈ Rank2Cert581.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert581.rows cert_r2vi

theorem congruent591 : ∀ x, x ∈ CongruentPoints591.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints591.pts cert591
theorem congruent_rank2vj : ∀ x, x ∈ Rank2Cert582.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert582.rows cert_r2vj

theorem congruent592 : ∀ x, x ∈ CongruentPoints592.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints592.pts cert592
theorem congruent_rank2vk : ∀ x, x ∈ Rank2Cert583.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert583.rows cert_r2vk

theorem congruent593 : ∀ x, x ∈ CongruentPoints593.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints593.pts cert593
theorem congruent_rank2vl : ∀ x, x ∈ Rank2Cert584.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert584.rows cert_r2vl

theorem congruent594 : ∀ x, x ∈ CongruentPoints594.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints594.pts cert594
theorem congruent_rank2vm : ∀ x, x ∈ Rank2Cert585.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert585.rows cert_r2vm

theorem congruent595 : ∀ x, x ∈ CongruentPoints595.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints595.pts cert595
theorem congruent_rank2vn : ∀ x, x ∈ Rank2Cert586.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert586.rows cert_r2vn

theorem congruent596 : ∀ x, x ∈ CongruentPoints596.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints596.pts cert596
theorem congruent_rank2vo : ∀ x, x ∈ Rank2Cert587.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert587.rows cert_r2vo

theorem congruent597 : ∀ x, x ∈ CongruentPoints597.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints597.pts cert597
theorem congruent_rank2vp : ∀ x, x ∈ Rank2Cert588.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert588.rows cert_r2vp

theorem congruent598 : ∀ x, x ∈ CongruentPoints598.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints598.pts cert598
theorem congruent_rank2vq : ∀ x, x ∈ Rank2Cert589.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert589.rows cert_r2vq

theorem congruent599 : ∀ x, x ∈ CongruentPoints599.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints599.pts cert599
theorem congruent_rank2vr : ∀ x, x ∈ Rank2Cert590.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert590.rows cert_r2vr

theorem congruent600 : ∀ x, x ∈ CongruentPoints600.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints600.pts cert600
theorem congruent_rank2vs : ∀ x, x ∈ Rank2Cert591.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert591.rows cert_r2vs

theorem congruent601 : ∀ x, x ∈ CongruentPoints601.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints601.pts cert601
theorem congruent_rank2vt : ∀ x, x ∈ Rank2Cert592.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert592.rows cert_r2vt

theorem congruent602 : ∀ x, x ∈ CongruentPoints602.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints602.pts cert602
theorem congruent_rank2vu : ∀ x, x ∈ Rank2Cert593.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert593.rows cert_r2vu

theorem congruent603 : ∀ x, x ∈ CongruentPoints603.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints603.pts cert603
theorem congruent_rank2vv : ∀ x, x ∈ Rank2Cert594.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert594.rows cert_r2vv

theorem congruent604 : ∀ x, x ∈ CongruentPoints604.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints604.pts cert604
theorem congruent_rank2vw : ∀ x, x ∈ Rank2Cert595.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert595.rows cert_r2vw

theorem congruent605 : ∀ x, x ∈ CongruentPoints605.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints605.pts cert605
theorem congruent_rank2vx : ∀ x, x ∈ Rank2Cert596.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert596.rows cert_r2vx

theorem congruent606 : ∀ x, x ∈ CongruentPoints606.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints606.pts cert606
theorem congruent_rank2vy : ∀ x, x ∈ Rank2Cert597.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert597.rows cert_r2vy

theorem congruent607 : ∀ x, x ∈ CongruentPoints607.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints607.pts cert607
theorem congruent_rank2vz : ∀ x, x ∈ Rank2Cert598.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert598.rows cert_r2vz

theorem congruent608 : ∀ x, x ∈ CongruentPoints608.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints608.pts cert608
theorem congruent_rank2wa : ∀ x, x ∈ Rank2Cert599.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert599.rows cert_r2wa

theorem congruent609 : ∀ x, x ∈ CongruentPoints609.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints609.pts cert609
theorem congruent_rank2wb : ∀ x, x ∈ Rank2Cert600.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert600.rows cert_r2wb

theorem congruent610 : ∀ x, x ∈ CongruentPoints610.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints610.pts cert610
theorem congruent_rank2wc : ∀ x, x ∈ Rank2Cert601.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert601.rows cert_r2wc

theorem congruent611 : ∀ x, x ∈ CongruentPoints611.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints611.pts cert611
theorem congruent_rank2wd : ∀ x, x ∈ Rank2Cert602.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert602.rows cert_r2wd

theorem congruent612 : ∀ x, x ∈ CongruentPoints612.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints612.pts cert612
theorem congruent_rank2we : ∀ x, x ∈ Rank2Cert603.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert603.rows cert_r2we

theorem congruent613 : ∀ x, x ∈ CongruentPoints613.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints613.pts cert613
theorem congruent_rank2wf : ∀ x, x ∈ Rank2Cert604.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert604.rows cert_r2wf

theorem congruent614 : ∀ x, x ∈ CongruentPoints614.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints614.pts cert614
theorem congruent_rank2wg : ∀ x, x ∈ Rank2Cert605.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert605.rows cert_r2wg

theorem congruent615 : ∀ x, x ∈ CongruentPoints615.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints615.pts cert615
theorem congruent_rank2wh : ∀ x, x ∈ Rank2Cert606.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert606.rows cert_r2wh

theorem congruent616 : ∀ x, x ∈ CongruentPoints616.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints616.pts cert616
theorem congruent_rank2wi : ∀ x, x ∈ Rank2Cert607.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert607.rows cert_r2wi

theorem congruent617 : ∀ x, x ∈ CongruentPoints617.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints617.pts cert617
theorem congruent_rank2wj : ∀ x, x ∈ Rank2Cert608.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert608.rows cert_r2wj

theorem congruent618 : ∀ x, x ∈ CongruentPoints618.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints618.pts cert618
theorem congruent_rank2wk : ∀ x, x ∈ Rank2Cert609.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert609.rows cert_r2wk

theorem congruent619 : ∀ x, x ∈ CongruentPoints619.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints619.pts cert619
theorem congruent_rank2wl : ∀ x, x ∈ Rank2Cert610.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert610.rows cert_r2wl

theorem congruent620 : ∀ x, x ∈ CongruentPoints620.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints620.pts cert620
theorem congruent_rank2wm : ∀ x, x ∈ Rank2Cert611.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert611.rows cert_r2wm

theorem congruent621 : ∀ x, x ∈ CongruentPoints621.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints621.pts cert621
theorem congruent_rank2wn : ∀ x, x ∈ Rank2Cert612.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert612.rows cert_r2wn

theorem congruent622 : ∀ x, x ∈ CongruentPoints622.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints622.pts cert622
theorem congruent_rank2wo : ∀ x, x ∈ Rank2Cert613.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert613.rows cert_r2wo

theorem congruent623 : ∀ x, x ∈ CongruentPoints623.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints623.pts cert623
theorem congruent_rank2wp : ∀ x, x ∈ Rank2Cert614.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert614.rows cert_r2wp

theorem congruent624 : ∀ x, x ∈ CongruentPoints624.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints624.pts cert624
theorem congruent_rank2wq : ∀ x, x ∈ Rank2Cert615.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert615.rows cert_r2wq

theorem congruent625 : ∀ x, x ∈ CongruentPoints625.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints625.pts cert625
theorem congruent_rank2wr : ∀ x, x ∈ Rank2Cert616.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert616.rows cert_r2wr

theorem congruent626 : ∀ x, x ∈ CongruentPoints626.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints626.pts cert626
theorem congruent_rank2ws : ∀ x, x ∈ Rank2Cert617.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert617.rows cert_r2ws

theorem congruent627 : ∀ x, x ∈ CongruentPoints627.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints627.pts cert627
theorem congruent_rank2wt : ∀ x, x ∈ Rank2Cert618.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert618.rows cert_r2wt

theorem congruent628 : ∀ x, x ∈ CongruentPoints628.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints628.pts cert628
theorem congruent_rank2wu : ∀ x, x ∈ Rank2Cert619.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert619.rows cert_r2wu

theorem congruent629 : ∀ x, x ∈ CongruentPoints629.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints629.pts cert629
theorem congruent_rank2wv : ∀ x, x ∈ Rank2Cert620.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert620.rows cert_r2wv

theorem congruent630 : ∀ x, x ∈ CongruentPoints630.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints630.pts cert630
theorem congruent_rank2ww : ∀ x, x ∈ Rank2Cert621.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert621.rows cert_r2ww

theorem congruent631 : ∀ x, x ∈ CongruentPoints631.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints631.pts cert631
theorem congruent_rank2wx : ∀ x, x ∈ Rank2Cert622.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert622.rows cert_r2wx

theorem congruent632 : ∀ x, x ∈ CongruentPoints632.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints632.pts cert632
theorem congruent_rank2wy : ∀ x, x ∈ Rank2Cert623.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert623.rows cert_r2wy

theorem congruent633 : ∀ x, x ∈ CongruentPoints633.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints633.pts cert633
theorem congruent_rank2wz : ∀ x, x ∈ Rank2Cert624.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert624.rows cert_r2wz

theorem congruent634 : ∀ x, x ∈ CongruentPoints634.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints634.pts cert634
theorem congruent_rank2xa : ∀ x, x ∈ Rank2Cert625.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert625.rows cert_r2xa

theorem congruent635 : ∀ x, x ∈ CongruentPoints635.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints635.pts cert635
theorem congruent_rank2xb : ∀ x, x ∈ Rank2Cert626.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert626.rows cert_r2xb

theorem congruent636 : ∀ x, x ∈ CongruentPoints636.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints636.pts cert636
theorem congruent_rank2xc : ∀ x, x ∈ Rank2Cert627.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert627.rows cert_r2xc

theorem congruent637 : ∀ x, x ∈ CongruentPoints637.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints637.pts cert637
theorem congruent_rank2xd : ∀ x, x ∈ Rank2Cert628.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert628.rows cert_r2xd

theorem congruent638 : ∀ x, x ∈ CongruentPoints638.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints638.pts cert638
theorem congruent_rank2xe : ∀ x, x ∈ Rank2Cert629.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert629.rows cert_r2xe

theorem congruent639 : ∀ x, x ∈ CongruentPoints639.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints639.pts cert639
theorem congruent_rank2xf : ∀ x, x ∈ Rank2Cert630.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert630.rows cert_r2xf

theorem congruent640 : ∀ x, x ∈ CongruentPoints640.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints640.pts cert640
theorem congruent_rank2xg : ∀ x, x ∈ Rank2Cert631.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert631.rows cert_r2xg

theorem congruent641 : ∀ x, x ∈ CongruentPoints641.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints641.pts cert641
theorem congruent_rank2xh : ∀ x, x ∈ Rank2Cert632.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert632.rows cert_r2xh

theorem congruent642 : ∀ x, x ∈ CongruentPoints642.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints642.pts cert642
theorem congruent_rank2xi : ∀ x, x ∈ Rank2Cert633.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert633.rows cert_r2xi

theorem congruent643 : ∀ x, x ∈ CongruentPoints643.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints643.pts cert643
theorem congruent_rank2xj : ∀ x, x ∈ Rank2Cert634.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert634.rows cert_r2xj

theorem congruent644 : ∀ x, x ∈ CongruentPoints644.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints644.pts cert644
theorem congruent_rank2xk : ∀ x, x ∈ Rank2Cert635.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert635.rows cert_r2xk

theorem congruent645 : ∀ x, x ∈ CongruentPoints645.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints645.pts cert645
theorem congruent_rank2xl : ∀ x, x ∈ Rank2Cert636.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert636.rows cert_r2xl

theorem congruent646 : ∀ x, x ∈ CongruentPoints646.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints646.pts cert646
theorem congruent_rank2xm : ∀ x, x ∈ Rank2Cert637.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert637.rows cert_r2xm

theorem congruent647 : ∀ x, x ∈ CongruentPoints647.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints647.pts cert647
theorem congruent_rank2xn : ∀ x, x ∈ Rank2Cert638.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert638.rows cert_r2xn

theorem congruent648 : ∀ x, x ∈ CongruentPoints648.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints648.pts cert648
theorem congruent_rank2xo : ∀ x, x ∈ Rank2Cert639.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert639.rows cert_r2xo

theorem congruent649 : ∀ x, x ∈ CongruentPoints649.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints649.pts cert649
theorem congruent_rank2xp : ∀ x, x ∈ Rank2Cert640.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert640.rows cert_r2xp

theorem congruent650 : ∀ x, x ∈ CongruentPoints650.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints650.pts cert650
theorem congruent_rank2xq : ∀ x, x ∈ Rank2Cert641.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert641.rows cert_r2xq

theorem congruent651 : ∀ x, x ∈ CongruentPoints651.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints651.pts cert651
theorem congruent_rank2xr : ∀ x, x ∈ Rank2Cert642.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert642.rows cert_r2xr

theorem congruent652 : ∀ x, x ∈ CongruentPoints652.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints652.pts cert652
theorem congruent_rank2xs : ∀ x, x ∈ Rank2Cert643.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert643.rows cert_r2xs

theorem congruent653 : ∀ x, x ∈ CongruentPoints653.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints653.pts cert653
theorem congruent_rank2xt : ∀ x, x ∈ Rank2Cert644.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert644.rows cert_r2xt

theorem congruent654 : ∀ x, x ∈ CongruentPoints654.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints654.pts cert654
theorem congruent_rank2xu : ∀ x, x ∈ Rank2Cert645.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert645.rows cert_r2xu

theorem congruent655 : ∀ x, x ∈ CongruentPoints655.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints655.pts cert655
theorem congruent_rank2xv : ∀ x, x ∈ Rank2Cert646.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert646.rows cert_r2xv

theorem congruent656 : ∀ x, x ∈ CongruentPoints656.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints656.pts cert656
theorem congruent_rank2xw : ∀ x, x ∈ Rank2Cert647.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert647.rows cert_r2xw

theorem congruent657 : ∀ x, x ∈ CongruentPoints657.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints657.pts cert657
theorem congruent_rank2xx : ∀ x, x ∈ Rank2Cert648.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert648.rows cert_r2xx

theorem congruent658 : ∀ x, x ∈ CongruentPoints658.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints658.pts cert658
theorem congruent_rank2xy : ∀ x, x ∈ Rank2Cert649.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert649.rows cert_r2xy

theorem congruent659 : ∀ x, x ∈ CongruentPoints659.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints659.pts cert659
theorem congruent_rank2xz : ∀ x, x ∈ Rank2Cert650.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert650.rows cert_r2xz

theorem congruent660 : ∀ x, x ∈ CongruentPoints660.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints660.pts cert660
theorem congruent_rank2ya : ∀ x, x ∈ Rank2Cert651.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert651.rows cert_r2ya

theorem congruent661 : ∀ x, x ∈ CongruentPoints661.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints661.pts cert661
theorem congruent_rank2yb : ∀ x, x ∈ Rank2Cert652.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert652.rows cert_r2yb

theorem congruent662 : ∀ x, x ∈ CongruentPoints662.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints662.pts cert662
theorem congruent_rank2yc : ∀ x, x ∈ Rank2Cert653.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert653.rows cert_r2yc

theorem congruent663 : ∀ x, x ∈ CongruentPoints663.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints663.pts cert663
theorem congruent_rank2yd : ∀ x, x ∈ Rank2Cert654.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert654.rows cert_r2yd

theorem congruent664 : ∀ x, x ∈ CongruentPoints664.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints664.pts cert664
theorem congruent_rank2ye : ∀ x, x ∈ Rank2Cert655.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert655.rows cert_r2ye

theorem congruent665 : ∀ x, x ∈ CongruentPoints665.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints665.pts cert665
theorem congruent_rank2yf : ∀ x, x ∈ Rank2Cert656.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert656.rows cert_r2yf

theorem congruent666 : ∀ x, x ∈ CongruentPoints666.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints666.pts cert666
theorem congruent_rank2yg : ∀ x, x ∈ Rank2Cert657.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert657.rows cert_r2yg

theorem congruent667 : ∀ x, x ∈ CongruentPoints667.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints667.pts cert667
theorem congruent_rank2yh : ∀ x, x ∈ Rank2Cert658.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert658.rows cert_r2yh

theorem congruent668 : ∀ x, x ∈ CongruentPoints668.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints668.pts cert668
theorem congruent_rank2yi : ∀ x, x ∈ Rank2Cert659.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert659.rows cert_r2yi

theorem congruent669 : ∀ x, x ∈ CongruentPoints669.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints669.pts cert669
theorem congruent_rank2yj : ∀ x, x ∈ Rank2Cert660.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert660.rows cert_r2yj

theorem congruent670 : ∀ x, x ∈ CongruentPoints670.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints670.pts cert670
theorem congruent_rank2yk : ∀ x, x ∈ Rank2Cert661.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert661.rows cert_r2yk

theorem congruent671 : ∀ x, x ∈ CongruentPoints671.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints671.pts cert671
theorem congruent_rank2yl : ∀ x, x ∈ Rank2Cert662.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert662.rows cert_r2yl

theorem congruent672 : ∀ x, x ∈ CongruentPoints672.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints672.pts cert672
theorem congruent_rank2ym : ∀ x, x ∈ Rank2Cert663.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert663.rows cert_r2ym

theorem congruent673 : ∀ x, x ∈ CongruentPoints673.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints673.pts cert673
theorem congruent_rank2yn : ∀ x, x ∈ Rank2Cert664.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert664.rows cert_r2yn

theorem congruent674 : ∀ x, x ∈ CongruentPoints674.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints674.pts cert674
theorem congruent_rank2yo : ∀ x, x ∈ Rank2Cert665.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert665.rows cert_r2yo

theorem congruent675 : ∀ x, x ∈ CongruentPoints675.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints675.pts cert675
theorem congruent_rank2yp : ∀ x, x ∈ Rank2Cert666.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert666.rows cert_r2yp

theorem congruent676 : ∀ x, x ∈ CongruentPoints676.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints676.pts cert676
theorem congruent_rank2yq : ∀ x, x ∈ Rank2Cert667.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert667.rows cert_r2yq

theorem congruent677 : ∀ x, x ∈ CongruentPoints677.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints677.pts cert677
theorem congruent_rank2yr : ∀ x, x ∈ Rank2Cert668.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert668.rows cert_r2yr

theorem congruent678 : ∀ x, x ∈ CongruentPoints678.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints678.pts cert678
theorem congruent_rank2ys : ∀ x, x ∈ Rank2Cert669.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert669.rows cert_r2ys

theorem congruent679 : ∀ x, x ∈ CongruentPoints679.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints679.pts cert679
theorem congruent_rank2yt : ∀ x, x ∈ Rank2Cert670.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert670.rows cert_r2yt

theorem congruent680 : ∀ x, x ∈ CongruentPoints680.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints680.pts cert680
theorem congruent_rank2yu : ∀ x, x ∈ Rank2Cert671.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert671.rows cert_r2yu

theorem congruent681 : ∀ x, x ∈ CongruentPoints681.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints681.pts cert681
theorem congruent_rank2yv : ∀ x, x ∈ Rank2Cert672.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert672.rows cert_r2yv

theorem congruent682 : ∀ x, x ∈ CongruentPoints682.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints682.pts cert682
theorem congruent_rank2yw : ∀ x, x ∈ Rank2Cert673.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert673.rows cert_r2yw

theorem congruent683 : ∀ x, x ∈ CongruentPoints683.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints683.pts cert683
theorem congruent_rank2yx : ∀ x, x ∈ Rank2Cert674.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert674.rows cert_r2yx

theorem congruent684 : ∀ x, x ∈ CongruentPoints684.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints684.pts cert684
theorem congruent_rank2yy : ∀ x, x ∈ Rank2Cert675.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert675.rows cert_r2yy

theorem congruent685 : ∀ x, x ∈ CongruentPoints685.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints685.pts cert685
theorem congruent_rank2yz : ∀ x, x ∈ Rank2Cert676.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert676.rows cert_r2yz

theorem congruent686 : ∀ x, x ∈ CongruentPoints686.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints686.pts cert686
theorem congruent_rank2za : ∀ x, x ∈ Rank2Cert677.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert677.rows cert_r2za

theorem congruent687 : ∀ x, x ∈ CongruentPoints687.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints687.pts cert687
theorem congruent_rank2zb : ∀ x, x ∈ Rank2Cert678.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert678.rows cert_r2zb

theorem congruent688 : ∀ x, x ∈ CongruentPoints688.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints688.pts cert688
theorem congruent_rank2zc : ∀ x, x ∈ Rank2Cert679.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert679.rows cert_r2zc

theorem congruent689 : ∀ x, x ∈ CongruentPoints689.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints689.pts cert689
theorem congruent_rank2zd : ∀ x, x ∈ Rank2Cert680.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert680.rows cert_r2zd

theorem congruent690 : ∀ x, x ∈ CongruentPoints690.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints690.pts cert690
theorem congruent_rank2ze : ∀ x, x ∈ Rank2Cert681.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert681.rows cert_r2ze

theorem congruent691 : ∀ x, x ∈ CongruentPoints691.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints691.pts cert691
theorem congruent_rank2zf : ∀ x, x ∈ Rank2Cert682.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert682.rows cert_r2zf

theorem congruent692 : ∀ x, x ∈ CongruentPoints692.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints692.pts cert692
theorem congruent_rank2zg : ∀ x, x ∈ Rank2Cert683.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert683.rows cert_r2zg

theorem congruent693 : ∀ x, x ∈ CongruentPoints693.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints693.pts cert693
theorem congruent_rank2zh : ∀ x, x ∈ Rank2Cert684.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert684.rows cert_r2zh

theorem congruent694 : ∀ x, x ∈ CongruentPoints694.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints694.pts cert694
theorem congruent_rank2zi : ∀ x, x ∈ Rank2Cert685.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert685.rows cert_r2zi

theorem congruent695 : ∀ x, x ∈ CongruentPoints695.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints695.pts cert695
theorem congruent_rank2zj : ∀ x, x ∈ Rank2Cert686.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert686.rows cert_r2zj

theorem congruent696 : ∀ x, x ∈ CongruentPoints696.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints696.pts cert696
theorem congruent_rank2zk : ∀ x, x ∈ Rank2Cert687.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert687.rows cert_r2zk

theorem congruent697 : ∀ x, x ∈ CongruentPoints697.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints697.pts cert697
theorem congruent_rank2zl : ∀ x, x ∈ Rank2Cert688.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert688.rows cert_r2zl

theorem congruent698 : ∀ x, x ∈ CongruentPoints698.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints698.pts cert698
theorem congruent_rank2zm : ∀ x, x ∈ Rank2Cert689.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert689.rows cert_r2zm

theorem congruent699 : ∀ x, x ∈ CongruentPoints699.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints699.pts cert699
theorem congruent_rank2zn : ∀ x, x ∈ Rank2Cert690.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert690.rows cert_r2zn

theorem congruent700 : ∀ x, x ∈ CongruentPoints700.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints700.pts cert700
theorem congruent_rank2zo : ∀ x, x ∈ Rank2Cert691.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert691.rows cert_r2zo

theorem congruent701 : ∀ x, x ∈ CongruentPoints701.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints701.pts cert701
theorem congruent_rank2zp : ∀ x, x ∈ Rank2Cert692.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert692.rows cert_r2zp

theorem congruent702 : ∀ x, x ∈ CongruentPoints702.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints702.pts cert702
theorem congruent_rank2zq : ∀ x, x ∈ Rank2Cert693.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert693.rows cert_r2zq

theorem congruent703 : ∀ x, x ∈ CongruentPoints703.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints703.pts cert703
theorem congruent_rank2zr : ∀ x, x ∈ Rank2Cert694.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert694.rows cert_r2zr

theorem congruent704 : ∀ x, x ∈ CongruentPoints704.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints704.pts cert704
theorem congruent_rank2zs : ∀ x, x ∈ Rank2Cert695.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert695.rows cert_r2zs

theorem congruent705 : ∀ x, x ∈ CongruentPoints705.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints705.pts cert705
theorem congruent_rank2zt : ∀ x, x ∈ Rank2Cert696.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert696.rows cert_r2zt

theorem congruent706 : ∀ x, x ∈ CongruentPoints706.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints706.pts cert706
theorem congruent_rank2zu : ∀ x, x ∈ Rank2Cert697.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert697.rows cert_r2zu

theorem congruent707 : ∀ x, x ∈ CongruentPoints707.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints707.pts cert707
theorem congruent_rank2zv : ∀ x, x ∈ Rank2Cert698.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert698.rows cert_r2zv

theorem congruent708 : ∀ x, x ∈ CongruentPoints708.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints708.pts cert708
theorem congruent_rank2zw : ∀ x, x ∈ Rank2Cert699.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert699.rows cert_r2zw

theorem congruent709 : ∀ x, x ∈ CongruentPoints709.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints709.pts cert709
theorem congruent_rank2zx : ∀ x, x ∈ Rank2Cert700.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert700.rows cert_r2zx

theorem congruent710 : ∀ x, x ∈ CongruentPoints710.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints710.pts cert710
theorem congruent_rank2zy : ∀ x, x ∈ Rank2Cert701.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert701.rows cert_r2zy

theorem congruent711 : ∀ x, x ∈ CongruentPoints711.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints711.pts cert711
theorem congruent_rank2zz : ∀ x, x ∈ Rank2Cert702.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert702.rows cert_r2zz

theorem congruent712 : ∀ x, x ∈ CongruentPoints712.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints712.pts cert712
theorem congruent_rank2zza : ∀ x, x ∈ Rank2Cert703.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert703.rows cert_r2zza

theorem congruent713 : ∀ x, x ∈ CongruentPoints713.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints713.pts cert713
theorem congruent_rank2zzb : ∀ x, x ∈ Rank2Cert704.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert704.rows cert_r2zzb

theorem congruent714 : ∀ x, x ∈ CongruentPoints714.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints714.pts cert714
theorem congruent_rank2zzc : ∀ x, x ∈ Rank2Cert705.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert705.rows cert_r2zzc

theorem congruent715 : ∀ x, x ∈ CongruentPoints715.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints715.pts cert715
theorem congruent_rank2zzd : ∀ x, x ∈ Rank2Cert706.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert706.rows cert_r2zzd

theorem congruent716 : ∀ x, x ∈ CongruentPoints716.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints716.pts cert716
theorem congruent_rank2zze : ∀ x, x ∈ Rank2Cert707.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert707.rows cert_r2zze

theorem congruent717 : ∀ x, x ∈ CongruentPoints717.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints717.pts cert717
theorem congruent_rank2zzf : ∀ x, x ∈ Rank2Cert708.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert708.rows cert_r2zzf

theorem congruent718 : ∀ x, x ∈ CongruentPoints718.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints718.pts cert718
theorem congruent_rank2zzg : ∀ x, x ∈ Rank2Cert709.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert709.rows cert_r2zzg

theorem congruent719 : ∀ x, x ∈ CongruentPoints719.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints719.pts cert719
theorem congruent_rank2zzh : ∀ x, x ∈ Rank2Cert710.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert710.rows cert_r2zzh

theorem congruent720 : ∀ x, x ∈ CongruentPoints720.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints720.pts cert720
theorem congruent_rank2zzi : ∀ x, x ∈ Rank2Cert711.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert711.rows cert_r2zzi

theorem congruent721 : ∀ x, x ∈ CongruentPoints721.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints721.pts cert721
theorem congruent_rank2zzj : ∀ x, x ∈ Rank2Cert712.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert712.rows cert_r2zzj

theorem congruent722 : ∀ x, x ∈ CongruentPoints722.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints722.pts cert722
theorem congruent_rank2zzk : ∀ x, x ∈ Rank2Cert713.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert713.rows cert_r2zzk

theorem congruent723 : ∀ x, x ∈ CongruentPoints723.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints723.pts cert723
theorem congruent_rank2zzl : ∀ x, x ∈ Rank2Cert714.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert714.rows cert_r2zzl

theorem congruent724 : ∀ x, x ∈ CongruentPoints724.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints724.pts cert724
theorem congruent_rank2zzm : ∀ x, x ∈ Rank2Cert715.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert715.rows cert_r2zzm

theorem congruent725 : ∀ x, x ∈ CongruentPoints725.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints725.pts cert725
theorem congruent_rank2zzn : ∀ x, x ∈ Rank2Cert716.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert716.rows cert_r2zzn

theorem congruent726 : ∀ x, x ∈ CongruentPoints726.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints726.pts cert726
theorem congruent_rank2zzo : ∀ x, x ∈ Rank2Cert717.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert717.rows cert_r2zzo

theorem congruent727 : ∀ x, x ∈ CongruentPoints727.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints727.pts cert727
theorem congruent_rank2zzp : ∀ x, x ∈ Rank2Cert718.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert718.rows cert_r2zzp

theorem congruent728 : ∀ x, x ∈ CongruentPoints728.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints728.pts cert728
theorem congruent_rank2zzq : ∀ x, x ∈ Rank2Cert719.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert719.rows cert_r2zzq

theorem congruent729 : ∀ x, x ∈ CongruentPoints729.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints729.pts cert729
theorem congruent_rank2zzr : ∀ x, x ∈ Rank2Cert720.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert720.rows cert_r2zzr

theorem congruent730 : ∀ x, x ∈ CongruentPoints730.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints730.pts cert730
theorem congruent_rank2zzs : ∀ x, x ∈ Rank2Cert721.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert721.rows cert_r2zzs

theorem congruent731 : ∀ x, x ∈ CongruentPoints731.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints731.pts cert731
theorem congruent_rank2zzt : ∀ x, x ∈ Rank2Cert722.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert722.rows cert_r2zzt

theorem congruent732 : ∀ x, x ∈ CongruentPoints732.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints732.pts cert732
theorem congruent_rank2zzu : ∀ x, x ∈ Rank2Cert723.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert723.rows cert_r2zzu

theorem congruent733 : ∀ x, x ∈ CongruentPoints733.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints733.pts cert733
theorem congruent_rank2zzv : ∀ x, x ∈ Rank2Cert724.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert724.rows cert_r2zzv

theorem congruent734 : ∀ x, x ∈ CongruentPoints734.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints734.pts cert734
theorem congruent_rank2zzw : ∀ x, x ∈ Rank2Cert725.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert725.rows cert_r2zzw

theorem congruent735 : ∀ x, x ∈ CongruentPoints735.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints735.pts cert735
theorem congruent_rank2zzx : ∀ x, x ∈ Rank2Cert726.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert726.rows cert_r2zzx

theorem congruent736 : ∀ x, x ∈ CongruentPoints736.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints736.pts cert736
theorem congruent_rank2zzy : ∀ x, x ∈ Rank2Cert727.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert727.rows cert_r2zzy

theorem congruent737 : ∀ x, x ∈ CongruentPoints737.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints737.pts cert737
theorem congruent_rank2zzz : ∀ x, x ∈ Rank2Cert728.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert728.rows cert_r2zzz

theorem congruent738 : ∀ x, x ∈ CongruentPoints738.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints738.pts cert738
theorem congruent_rank2zzza : ∀ x, x ∈ Rank2Cert729.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert729.rows cert_r2zzza

theorem congruent739 : ∀ x, x ∈ CongruentPoints739.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints739.pts cert739
theorem congruent_rank2zzzb : ∀ x, x ∈ Rank2Cert730.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert730.rows cert_r2zzzb

theorem congruent740 : ∀ x, x ∈ CongruentPoints740.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints740.pts cert740
theorem congruent_rank2zzzc : ∀ x, x ∈ Rank2Cert731.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert731.rows cert_r2zzzc

theorem congruent741 : ∀ x, x ∈ CongruentPoints741.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints741.pts cert741
theorem congruent_rank2zzzd : ∀ x, x ∈ Rank2Cert732.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert732.rows cert_r2zzzd

theorem congruent742 : ∀ x, x ∈ CongruentPoints742.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints742.pts cert742
theorem congruent_rank2zzze : ∀ x, x ∈ Rank2Cert733.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert733.rows cert_r2zzze

theorem congruent743 : ∀ x, x ∈ CongruentPoints743.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints743.pts cert743
theorem congruent_rank2zzzf : ∀ x, x ∈ Rank2Cert734.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert734.rows cert_r2zzzf

theorem congruent744 : ∀ x, x ∈ CongruentPoints744.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints744.pts cert744
theorem congruent_rank2zzzg : ∀ x, x ∈ Rank2Cert735.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert735.rows cert_r2zzzg

theorem congruent745 : ∀ x, x ∈ CongruentPoints745.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints745.pts cert745
theorem congruent_rank2zzzh : ∀ x, x ∈ Rank2Cert736.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert736.rows cert_r2zzzh

theorem congruent746 : ∀ x, x ∈ CongruentPoints746.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints746.pts cert746
theorem congruent_rank2zzzi : ∀ x, x ∈ Rank2Cert737.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert737.rows cert_r2zzzi

theorem congruent747 : ∀ x, x ∈ CongruentPoints747.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints747.pts cert747
theorem congruent_rank2zzzj : ∀ x, x ∈ Rank2Cert738.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert738.rows cert_r2zzzj

theorem congruent748 : ∀ x, x ∈ CongruentPoints748.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints748.pts cert748
theorem congruent_rank2zzzk : ∀ x, x ∈ Rank2Cert739.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert739.rows cert_r2zzzk

theorem congruent749 : ∀ x, x ∈ CongruentPoints749.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints749.pts cert749
theorem congruent_rank2zzzl : ∀ x, x ∈ Rank2Cert740.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert740.rows cert_r2zzzl

theorem congruent750 : ∀ x, x ∈ CongruentPoints750.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints750.pts cert750
theorem congruent_rank2zzzm : ∀ x, x ∈ Rank2Cert741.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert741.rows cert_r2zzzm

theorem congruent751 : ∀ x, x ∈ CongruentPoints751.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints751.pts cert751
theorem congruent_rank2zzzn : ∀ x, x ∈ Rank2Cert742.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert742.rows cert_r2zzzn

theorem congruent752 : ∀ x, x ∈ CongruentPoints752.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints752.pts cert752
theorem congruent_rank2zzzo : ∀ x, x ∈ Rank2Cert743.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert743.rows cert_r2zzzo

theorem congruent753 : ∀ x, x ∈ CongruentPoints753.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints753.pts cert753
theorem congruent_rank2zzzp : ∀ x, x ∈ Rank2Cert744.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert744.rows cert_r2zzzp

theorem congruent754 : ∀ x, x ∈ CongruentPoints754.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints754.pts cert754
theorem congruent_rank2zzzq : ∀ x, x ∈ Rank2Cert745.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert745.rows cert_r2zzzq

theorem congruent755 : ∀ x, x ∈ CongruentPoints755.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints755.pts cert755
theorem congruent_rank2zzzr : ∀ x, x ∈ Rank2Cert746.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert746.rows cert_r2zzzr

theorem congruent756 : ∀ x, x ∈ CongruentPoints756.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints756.pts cert756
theorem congruent_rank2zzzs : ∀ x, x ∈ Rank2Cert747.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert747.rows cert_r2zzzs

theorem congruent757 : ∀ x, x ∈ CongruentPoints757.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints757.pts cert757
theorem congruent_rank2zzzt : ∀ x, x ∈ Rank2Cert748.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert748.rows cert_r2zzzt

theorem congruent758 : ∀ x, x ∈ CongruentPoints758.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints758.pts cert758
theorem congruent_rank2zzzu : ∀ x, x ∈ Rank2Cert749.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert749.rows cert_r2zzzu

theorem congruent759 : ∀ x, x ∈ CongruentPoints759.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints759.pts cert759
theorem congruent_rank2zzzv : ∀ x, x ∈ Rank2Cert750.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert750.rows cert_r2zzzv

theorem congruent760 : ∀ x, x ∈ CongruentPoints760.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints760.pts cert760
theorem congruent_rank2zzzw : ∀ x, x ∈ Rank2Cert751.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert751.rows cert_r2zzzw

theorem congruent761 : ∀ x, x ∈ CongruentPoints761.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints761.pts cert761
theorem congruent_rank2zzzx : ∀ x, x ∈ Rank2Cert752.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert752.rows cert_r2zzzx

theorem congruent762 : ∀ x, x ∈ CongruentPoints762.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints762.pts cert762
theorem congruent_rank2zzzy : ∀ x, x ∈ Rank2Cert753.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert753.rows cert_r2zzzy

theorem congruent763 : ∀ x, x ∈ CongruentPoints763.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints763.pts cert763
theorem congruent_rank2zzzz : ∀ x, x ∈ Rank2Cert754.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert754.rows cert_r2zzzz

theorem congruent764 : ∀ x, x ∈ CongruentPoints764.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints764.pts cert764
theorem congruent_rank2zzzza : ∀ x, x ∈ Rank2Cert755.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert755.rows cert_r2zzzza

theorem congruent765 : ∀ x, x ∈ CongruentPoints765.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints765.pts cert765
theorem congruent_rank2zzzzb : ∀ x, x ∈ Rank2Cert756.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert756.rows cert_r2zzzzb

theorem congruent766 : ∀ x, x ∈ CongruentPoints766.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints766.pts cert766
theorem congruent_rank2zzzzc : ∀ x, x ∈ Rank2Cert757.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert757.rows cert_r2zzzzc

theorem congruent767 : ∀ x, x ∈ CongruentPoints767.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints767.pts cert767
theorem congruent_rank2zzzzd : ∀ x, x ∈ Rank2Cert758.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert758.rows cert_r2zzzzd

theorem congruent768 : ∀ x, x ∈ CongruentPoints768.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints768.pts cert768
theorem congruent_rank2zzzze : ∀ x, x ∈ Rank2Cert759.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert759.rows cert_r2zzzze

theorem congruent769 : ∀ x, x ∈ CongruentPoints769.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints769.pts cert769
theorem congruent_rank2zzzzf : ∀ x, x ∈ Rank2Cert760.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert760.rows cert_r2zzzzf

theorem congruent770 : ∀ x, x ∈ CongruentPoints770.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints770.pts cert770
theorem congruent_rank2zzzzg : ∀ x, x ∈ Rank2Cert761.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert761.rows cert_r2zzzzg

theorem congruent771 : ∀ x, x ∈ CongruentPoints771.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints771.pts cert771
theorem congruent_rank2zzzzh : ∀ x, x ∈ Rank2Cert762.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert762.rows cert_r2zzzzh

theorem congruent772 : ∀ x, x ∈ CongruentPoints772.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints772.pts cert772
theorem congruent_rank2zzzzi : ∀ x, x ∈ Rank2Cert763.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert763.rows cert_r2zzzzi

theorem congruent773 : ∀ x, x ∈ CongruentPoints773.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints773.pts cert773
theorem congruent_rank2zzzzj : ∀ x, x ∈ Rank2Cert764.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert764.rows cert_r2zzzzj

theorem congruent774 : ∀ x, x ∈ CongruentPoints774.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints774.pts cert774
theorem congruent_rank2zzzzk : ∀ x, x ∈ Rank2Cert765.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert765.rows cert_r2zzzzk

theorem congruent775 : ∀ x, x ∈ CongruentPoints775.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints775.pts cert775
theorem congruent_rank2zzzzl : ∀ x, x ∈ Rank2Cert766.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert766.rows cert_r2zzzzl

theorem congruent776 : ∀ x, x ∈ CongruentPoints776.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints776.pts cert776
theorem congruent_rank2zzzzm : ∀ x, x ∈ Rank2Cert767.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert767.rows cert_r2zzzzm

theorem congruent777 : ∀ x, x ∈ CongruentPoints777.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints777.pts cert777
theorem congruent_rank2zzzzn : ∀ x, x ∈ Rank2Cert768.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert768.rows cert_r2zzzzn

theorem congruent778 : ∀ x, x ∈ CongruentPoints778.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints778.pts cert778
theorem congruent_rank2zzzzo : ∀ x, x ∈ Rank2Cert769.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert769.rows cert_r2zzzzo

theorem congruent779 : ∀ x, x ∈ CongruentPoints779.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints779.pts cert779
theorem congruent_rank2zzzzp : ∀ x, x ∈ Rank2Cert770.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert770.rows cert_r2zzzzp

theorem congruent780 : ∀ x, x ∈ CongruentPoints780.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints780.pts cert780
theorem congruent_rank2zzzzq : ∀ x, x ∈ Rank2Cert771.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert771.rows cert_r2zzzzq

theorem congruent781 : ∀ x, x ∈ CongruentPoints781.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints781.pts cert781
theorem congruent_rank2zzzzr : ∀ x, x ∈ Rank2Cert772.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert772.rows cert_r2zzzzr

theorem congruent782 : ∀ x, x ∈ CongruentPoints782.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints782.pts cert782
theorem congruent_rank2zzzzs : ∀ x, x ∈ Rank2Cert773.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert773.rows cert_r2zzzzs

theorem congruentHeeg1 : ∀ x, x ∈ HeegnerPoints1.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) HeegnerPoints1.pts certHeeg1

theorem congruent783 : ∀ x, x ∈ CongruentPoints783.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints783.pts cert783
theorem congruent_rank2zzzzt : ∀ x, x ∈ Rank2Cert774.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert774.rows cert_r2zzzzt

theorem congruent784 : ∀ x, x ∈ CongruentPoints784.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints784.pts cert784
theorem congruent_rank2zzzzu : ∀ x, x ∈ Rank2Cert775.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert775.rows cert_r2zzzzu

theorem congruent785 : ∀ x, x ∈ CongruentPoints785.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints785.pts cert785
theorem congruent_rank2zzzzv : ∀ x, x ∈ Rank2Cert776.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert776.rows cert_r2zzzzv

theorem congruent786 : ∀ x, x ∈ CongruentPoints786.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints786.pts cert786
theorem congruent_rank2zzzzw : ∀ x, x ∈ Rank2Cert777.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert777.rows cert_r2zzzzw

theorem congruent787 : ∀ x, x ∈ CongruentPoints787.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints787.pts cert787
theorem congruent_rank2zzzzx : ∀ x, x ∈ Rank2Cert778.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert778.rows cert_r2zzzzx

theorem congruent788 : ∀ x, x ∈ CongruentPoints788.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints788.pts cert788
theorem congruent_rank2zzzzy : ∀ x, x ∈ Rank2Cert779.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert779.rows cert_r2zzzzy

theorem congruent789 : ∀ x, x ∈ CongruentPoints789.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints789.pts cert789
theorem congruent_rank2zzzzz : ∀ x, x ∈ Rank2Cert780.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert780.rows cert_r2zzzzz

theorem congruent790 : ∀ x, x ∈ CongruentPoints790.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints790.pts cert790
theorem congruent_rank2zzzzza : ∀ x, x ∈ Rank2Cert781.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert781.rows cert_r2zzzzza

theorem congruent791 : ∀ x, x ∈ CongruentPoints791.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints791.pts cert791
theorem congruent_rank2zzzzzb : ∀ x, x ∈ Rank2Cert782.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert782.rows cert_r2zzzzzb

theorem congruent792 : ∀ x, x ∈ CongruentPoints792.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints792.pts cert792
theorem congruent_rank2zzzzzc : ∀ x, x ∈ Rank2Cert783.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert783.rows cert_r2zzzzzc

theorem congruent793 : ∀ x, x ∈ CongruentPoints793.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints793.pts cert793
theorem congruent_rank2zzzzzd : ∀ x, x ∈ Rank2Cert784.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert784.rows cert_r2zzzzzd

theorem congruent794 : ∀ x, x ∈ CongruentPoints794.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints794.pts cert794
theorem congruent_rank2zzzzze : ∀ x, x ∈ Rank2Cert785.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert785.rows cert_r2zzzzze

theorem congruent795 : ∀ x, x ∈ CongruentPoints795.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints795.pts cert795
theorem congruent_rank2zzzzzf : ∀ x, x ∈ Rank2Cert786.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert786.rows cert_r2zzzzzf

theorem congruent796 : ∀ x, x ∈ CongruentPoints796.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints796.pts cert796
theorem congruent_rank2zzzzzg : ∀ x, x ∈ Rank2Cert787.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert787.rows cert_r2zzzzzg

theorem congruent797 : ∀ x, x ∈ CongruentPoints797.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints797.pts cert797
theorem congruent_rank2zzzzzh : ∀ x, x ∈ Rank2Cert788.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert788.rows cert_r2zzzzzh

theorem congruent798 : ∀ x, x ∈ CongruentPoints798.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints798.pts cert798
theorem congruent_rank2zzzzzi : ∀ x, x ∈ Rank2Cert789.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert789.rows cert_r2zzzzzi

theorem congruent799 : ∀ x, x ∈ CongruentPoints799.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints799.pts cert799
theorem congruent_rank2zzzzzj : ∀ x, x ∈ Rank2Cert790.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert790.rows cert_r2zzzzzj

theorem congruent800 : ∀ x, x ∈ CongruentPoints800.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints800.pts cert800
theorem congruent_rank2zzzzzk : ∀ x, x ∈ Rank2Cert791.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert791.rows cert_r2zzzzzk

theorem congruent801 : ∀ x, x ∈ CongruentPoints801.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints801.pts cert801
theorem congruent_rank2zzzzzl : ∀ x, x ∈ Rank2Cert792.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert792.rows cert_r2zzzzzl

theorem congruent802 : ∀ x, x ∈ CongruentPoints802.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints802.pts cert802
theorem congruent_rank2zzzzzm : ∀ x, x ∈ Rank2Cert793.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert793.rows cert_r2zzzzzm

theorem congruent803 : ∀ x, x ∈ CongruentPoints803.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints803.pts cert803
theorem congruent_rank2zzzzzn : ∀ x, x ∈ Rank2Cert794.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert794.rows cert_r2zzzzzn

theorem congruent804 : ∀ x, x ∈ CongruentPoints804.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints804.pts cert804
theorem congruent_rank2zzzzzo : ∀ x, x ∈ Rank2Cert795.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert795.rows cert_r2zzzzzo

theorem congruent805 : ∀ x, x ∈ CongruentPoints805.pts → congruent x.1 :=
  all_cert (fun x => x.1) certRow (fun r h => cert_sound r.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 h) CongruentPoints805.pts cert805
theorem congruent_rank2zzzzzp : ∀ x, x ∈ Rank2Cert796.rows → congruent x.1 :=
  all_cert (fun x => x.1) certR2 (fun r h => cert_sound r.1 r.2.1.2.1 r.2.1.2.2.1 r.2.1.2.2.2 h) Rank2Cert796.rows cert_r2zzzzzp

end CongruentTriangle

#print axioms CongruentTriangle.tri_of_point
#print axioms CongruentTriangle.point_of_tri
#print axioms CongruentTriangle.cert_sound
#print axioms CongruentTriangle.pts0_on
#print axioms CongruentTriangle.congruent0
#print axioms CongruentTriangle.congruent5
#print axioms CongruentTriangle.congruent6
#print axioms CongruentTriangle.congruent7
#print axioms CongruentTriangle.congruent8
#print axioms CongruentTriangle.congruent_rank2
#print axioms CongruentTriangle.congruent_rank2b
#print axioms CongruentTriangle.congruent9
#print axioms CongruentTriangle.congruent_rank2c
#print axioms CongruentTriangle.congruent10
#print axioms CongruentTriangle.congruent_rank2d
#print axioms CongruentTriangle.congruent11
#print axioms CongruentTriangle.congruent_rank2e
#print axioms CongruentTriangle.congruent12
#print axioms CongruentTriangle.congruent_rank2f
#print axioms CongruentTriangle.congruent13
#print axioms CongruentTriangle.congruent_rank2g
#print axioms CongruentTriangle.congruent14
#print axioms CongruentTriangle.congruent_rank2h
#print axioms CongruentTriangle.congruent15
#print axioms CongruentTriangle.congruent_rank2i
#print axioms CongruentTriangle.congruent16
#print axioms CongruentTriangle.congruent_rank2j
#print axioms CongruentTriangle.congruent17
#print axioms CongruentTriangle.congruent_rank2k
#print axioms CongruentTriangle.congruent18
#print axioms CongruentTriangle.congruent_rank2l
#print axioms CongruentTriangle.congruent19
#print axioms CongruentTriangle.congruent_rank2m
#print axioms CongruentTriangle.congruent20
#print axioms CongruentTriangle.congruent_rank2n
#print axioms CongruentTriangle.congruent21
#print axioms CongruentTriangle.congruent_rank2o
#print axioms CongruentTriangle.congruent22
#print axioms CongruentTriangle.congruent_rank2p
#print axioms CongruentTriangle.congruent23
#print axioms CongruentTriangle.congruent_rank2q
#print axioms CongruentTriangle.congruent24
#print axioms CongruentTriangle.congruent_rank2r
#print axioms CongruentTriangle.congruent25
#print axioms CongruentTriangle.congruent_rank2s
#print axioms CongruentTriangle.congruent26
#print axioms CongruentTriangle.congruent_rank2t
#print axioms CongruentTriangle.congruent27
#print axioms CongruentTriangle.congruent_rank2u
#print axioms CongruentTriangle.congruent28
#print axioms CongruentTriangle.congruent_rank2v
#print axioms CongruentTriangle.congruent29
#print axioms CongruentTriangle.congruent_rank2w
#print axioms CongruentTriangle.congruent30
#print axioms CongruentTriangle.congruent_rank2x
#print axioms CongruentTriangle.congruent31
#print axioms CongruentTriangle.congruent_rank2y
#print axioms CongruentTriangle.congruent32
#print axioms CongruentTriangle.congruent_rank2z
#print axioms CongruentTriangle.congruent33
#print axioms CongruentTriangle.congruent_rank2aa
#print axioms CongruentTriangle.congruent34
#print axioms CongruentTriangle.congruent35
#print axioms CongruentTriangle.congruent_rank2ab
#print axioms CongruentTriangle.congruent36
#print axioms CongruentTriangle.congruent_rank2ac
#print axioms CongruentTriangle.congruent37
#print axioms CongruentTriangle.congruent_rank2ad
#print axioms CongruentTriangle.congruent38
#print axioms CongruentTriangle.congruent_rank2ae
#print axioms CongruentTriangle.congruent39
#print axioms CongruentTriangle.congruent_rank2af
#print axioms CongruentTriangle.congruent40
#print axioms CongruentTriangle.congruent_rank2ag
#print axioms CongruentTriangle.congruent41
#print axioms CongruentTriangle.congruent_rank2ah
#print axioms CongruentTriangle.congruent42
#print axioms CongruentTriangle.congruent_rank2ai
#print axioms CongruentTriangle.congruent43
#print axioms CongruentTriangle.congruent_rank2aj
#print axioms CongruentTriangle.congruent44
#print axioms CongruentTriangle.congruent_rank2ak
#print axioms CongruentTriangle.congruent45
#print axioms CongruentTriangle.congruent_rank2al
#print axioms CongruentTriangle.congruent46
#print axioms CongruentTriangle.congruent_rank2am
#print axioms CongruentTriangle.congruent47
#print axioms CongruentTriangle.congruent_rank2an
#print axioms CongruentTriangle.congruent48
#print axioms CongruentTriangle.congruent_rank2ao
#print axioms CongruentTriangle.congruent49
#print axioms CongruentTriangle.congruent_rank2ap
#print axioms CongruentTriangle.congruent50
#print axioms CongruentTriangle.congruent_rank2aq
#print axioms CongruentTriangle.congruent51
#print axioms CongruentTriangle.congruent_rank2ar
#print axioms CongruentTriangle.congruent52
#print axioms CongruentTriangle.congruent_rank2as
#print axioms CongruentTriangle.congruent53
#print axioms CongruentTriangle.congruent_rank2at
#print axioms CongruentTriangle.congruent54
#print axioms CongruentTriangle.congruent_rank2au
#print axioms CongruentTriangle.congruent55
#print axioms CongruentTriangle.congruent_rank2av
#print axioms CongruentTriangle.congruent56
#print axioms CongruentTriangle.congruent_rank2aw
#print axioms CongruentTriangle.congruent57
#print axioms CongruentTriangle.congruent_rank2ax
#print axioms CongruentTriangle.congruent58
#print axioms CongruentTriangle.congruent_rank2ay
#print axioms CongruentTriangle.congruent59
#print axioms CongruentTriangle.congruent_rank2az
#print axioms CongruentTriangle.congruent60
#print axioms CongruentTriangle.congruent_rank2ba
#print axioms CongruentTriangle.congruent61
#print axioms CongruentTriangle.congruent_rank2bb
#print axioms CongruentTriangle.congruent62
#print axioms CongruentTriangle.congruent_rank2bc
#print axioms CongruentTriangle.congruent63
#print axioms CongruentTriangle.congruent_rank2bd
#print axioms CongruentTriangle.congruent64
#print axioms CongruentTriangle.congruent_rank2be
#print axioms CongruentTriangle.congruent65
#print axioms CongruentTriangle.congruent_rank2bf
#print axioms CongruentTriangle.congruent66
#print axioms CongruentTriangle.congruent_rank2bg
#print axioms CongruentTriangle.congruent67
#print axioms CongruentTriangle.congruent_rank2bh
#print axioms CongruentTriangle.congruent68
#print axioms CongruentTriangle.congruent_rank2bi
#print axioms CongruentTriangle.congruent69
#print axioms CongruentTriangle.congruent_rank2bj
#print axioms CongruentTriangle.congruent70
#print axioms CongruentTriangle.congruent_rank2bk
#print axioms CongruentTriangle.congruent71
#print axioms CongruentTriangle.congruent_rank2bl
#print axioms CongruentTriangle.congruent72
#print axioms CongruentTriangle.congruent_rank2bm
#print axioms CongruentTriangle.congruent73
#print axioms CongruentTriangle.congruent_rank2bn
#print axioms CongruentTriangle.congruent74
#print axioms CongruentTriangle.congruent75
#print axioms CongruentTriangle.congruent76
#print axioms CongruentTriangle.congruent_rank2bo
#print axioms CongruentTriangle.congruent77
#print axioms CongruentTriangle.congruent_rank2bp
#print axioms CongruentTriangle.congruent78
#print axioms CongruentTriangle.congruent_rank2bq
#print axioms CongruentTriangle.congruent79
#print axioms CongruentTriangle.congruent_rank2br
#print axioms CongruentTriangle.congruent80
#print axioms CongruentTriangle.congruent_rank2bs
#print axioms CongruentTriangle.congruent81
#print axioms CongruentTriangle.congruent_rank2bt
#print axioms CongruentTriangle.congruent82
#print axioms CongruentTriangle.congruent_rank2bu
#print axioms CongruentTriangle.congruent83
#print axioms CongruentTriangle.congruent_rank2bv
#print axioms CongruentTriangle.congruent84
#print axioms CongruentTriangle.congruent_rank2bw
#print axioms CongruentTriangle.congruent85
#print axioms CongruentTriangle.congruent_rank2bx
#print axioms CongruentTriangle.congruent86
#print axioms CongruentTriangle.congruent_rank2by
#print axioms CongruentTriangle.congruent87
#print axioms CongruentTriangle.congruent_rank2bz
#print axioms CongruentTriangle.congruent88
#print axioms CongruentTriangle.congruent_rank2ca
#print axioms CongruentTriangle.congruent89
#print axioms CongruentTriangle.congruent_rank2cb
#print axioms CongruentTriangle.congruent90
#print axioms CongruentTriangle.congruent_rank2cc
#print axioms CongruentTriangle.congruent91
#print axioms CongruentTriangle.congruent_rank2cd
#print axioms CongruentTriangle.congruent92
#print axioms CongruentTriangle.congruent_rank2ce
#print axioms CongruentTriangle.congruent93
#print axioms CongruentTriangle.congruent_rank2cf
#print axioms CongruentTriangle.congruent94
#print axioms CongruentTriangle.congruent_rank2cg
#print axioms CongruentTriangle.congruent95
#print axioms CongruentTriangle.congruent_rank2ch
#print axioms CongruentTriangle.congruent96
#print axioms CongruentTriangle.congruent_rank2ci
#print axioms CongruentTriangle.congruent97
#print axioms CongruentTriangle.congruent_rank2cj
#print axioms CongruentTriangle.congruent98
#print axioms CongruentTriangle.congruent_rank2ck
#print axioms CongruentTriangle.congruent99
#print axioms CongruentTriangle.congruent_rank2cl
#print axioms CongruentTriangle.congruent100
#print axioms CongruentTriangle.congruent_rank2cm
#print axioms CongruentTriangle.congruent101
#print axioms CongruentTriangle.congruent_rank2cn
#print axioms CongruentTriangle.congruent102
#print axioms CongruentTriangle.congruent_rank2co
#print axioms CongruentTriangle.congruent103
#print axioms CongruentTriangle.congruent_rank2cp
#print axioms CongruentTriangle.congruent104
#print axioms CongruentTriangle.congruent_rank2cq
#print axioms CongruentTriangle.congruent105
#print axioms CongruentTriangle.congruent_rank2cr
#print axioms CongruentTriangle.congruent106
#print axioms CongruentTriangle.congruent_rank2cs
#print axioms CongruentTriangle.congruent107
#print axioms CongruentTriangle.congruent_rank2ct
#print axioms CongruentTriangle.congruent108
#print axioms CongruentTriangle.congruent_rank2cu
#print axioms CongruentTriangle.congruent109
#print axioms CongruentTriangle.congruent_rank2cv
#print axioms CongruentTriangle.congruent110
#print axioms CongruentTriangle.congruent_rank2cw
#print axioms CongruentTriangle.congruent111
#print axioms CongruentTriangle.congruent_rank2cx
#print axioms CongruentTriangle.congruent112
#print axioms CongruentTriangle.congruent_rank2cy
#print axioms CongruentTriangle.congruent113
#print axioms CongruentTriangle.congruent_rank2cz
#print axioms CongruentTriangle.congruent114
#print axioms CongruentTriangle.congruent_rank2da
#print axioms CongruentTriangle.congruent115
#print axioms CongruentTriangle.congruent_rank2db
#print axioms CongruentTriangle.congruent116
#print axioms CongruentTriangle.congruent_rank2dc
#print axioms CongruentTriangle.congruent117
#print axioms CongruentTriangle.congruent_rank2dd
#print axioms CongruentTriangle.congruent118
#print axioms CongruentTriangle.congruent_rank2de
#print axioms CongruentTriangle.congruent119
#print axioms CongruentTriangle.congruent_rank2df
#print axioms CongruentTriangle.congruent120
#print axioms CongruentTriangle.congruent_rank2dg
#print axioms CongruentTriangle.congruent121
#print axioms CongruentTriangle.congruent_rank2dh
#print axioms CongruentTriangle.congruent122
#print axioms CongruentTriangle.congruent_rank2di
#print axioms CongruentTriangle.congruent123
#print axioms CongruentTriangle.congruent_rank2dj
#print axioms CongruentTriangle.congruent124
#print axioms CongruentTriangle.congruent_rank2dk
#print axioms CongruentTriangle.congruent125
#print axioms CongruentTriangle.congruent_rank2dl
#print axioms CongruentTriangle.congruent126
#print axioms CongruentTriangle.congruent_rank2dm
#print axioms CongruentTriangle.congruent127
#print axioms CongruentTriangle.congruent_rank2dn
#print axioms CongruentTriangle.congruent128
#print axioms CongruentTriangle.congruent_rank2do
#print axioms CongruentTriangle.congruent129
#print axioms CongruentTriangle.congruent_rank2dp
#print axioms CongruentTriangle.congruent130
#print axioms CongruentTriangle.congruent_rank2dq
#print axioms CongruentTriangle.congruent131
#print axioms CongruentTriangle.congruent_rank2dr
#print axioms CongruentTriangle.congruent132
#print axioms CongruentTriangle.congruent_rank2ds
#print axioms CongruentTriangle.congruent133
#print axioms CongruentTriangle.congruent_rank2dt
#print axioms CongruentTriangle.congruent134
#print axioms CongruentTriangle.congruent_rank2du
#print axioms CongruentTriangle.congruent135
#print axioms CongruentTriangle.congruent_rank2dv
#print axioms CongruentTriangle.congruent136
#print axioms CongruentTriangle.congruent_rank2dw
#print axioms CongruentTriangle.congruent137
#print axioms CongruentTriangle.congruent_rank2dx
#print axioms CongruentTriangle.congruent138
#print axioms CongruentTriangle.congruent_rank2dy
#print axioms CongruentTriangle.congruent139
#print axioms CongruentTriangle.congruent_rank2dz
#print axioms CongruentTriangle.congruent140
#print axioms CongruentTriangle.congruent_rank2ea
#print axioms CongruentTriangle.congruent141
#print axioms CongruentTriangle.congruent_rank2eb
#print axioms CongruentTriangle.congruent142
#print axioms CongruentTriangle.congruent_rank2ec
#print axioms CongruentTriangle.congruent143
#print axioms CongruentTriangle.congruent_rank2ed
#print axioms CongruentTriangle.congruent144
#print axioms CongruentTriangle.congruent_rank2ee
#print axioms CongruentTriangle.congruent145
#print axioms CongruentTriangle.congruent_rank2ef
#print axioms CongruentTriangle.congruent146
#print axioms CongruentTriangle.congruent_rank2eg
#print axioms CongruentTriangle.congruent147
#print axioms CongruentTriangle.congruent_rank2eh
#print axioms CongruentTriangle.congruent148
#print axioms CongruentTriangle.congruent_rank2ei
#print axioms CongruentTriangle.congruent149
#print axioms CongruentTriangle.congruent_rank2ej
#print axioms CongruentTriangle.congruent150
#print axioms CongruentTriangle.congruent_rank2ek
#print axioms CongruentTriangle.congruent151
#print axioms CongruentTriangle.congruent_rank2el
#print axioms CongruentTriangle.congruent152
#print axioms CongruentTriangle.congruent_rank2em
#print axioms CongruentTriangle.congruent153
#print axioms CongruentTriangle.congruent_rank2en
#print axioms CongruentTriangle.congruent154
#print axioms CongruentTriangle.congruent_rank2eo
#print axioms CongruentTriangle.congruent155
#print axioms CongruentTriangle.congruent_rank2ep
#print axioms CongruentTriangle.congruent156
#print axioms CongruentTriangle.congruent_rank2eq
#print axioms CongruentTriangle.congruent157
#print axioms CongruentTriangle.congruent_rank2er
#print axioms CongruentTriangle.congruent158
#print axioms CongruentTriangle.congruent_rank2es
#print axioms CongruentTriangle.congruent159
#print axioms CongruentTriangle.congruent_rank2et
#print axioms CongruentTriangle.congruent160
#print axioms CongruentTriangle.congruent_rank2eu
#print axioms CongruentTriangle.congruent161
#print axioms CongruentTriangle.congruent_rank2ev
#print axioms CongruentTriangle.congruent162
#print axioms CongruentTriangle.congruent_rank2ew
#print axioms CongruentTriangle.congruent163
#print axioms CongruentTriangle.congruent_rank2ex
#print axioms CongruentTriangle.congruent164
#print axioms CongruentTriangle.congruent_rank2ey
#print axioms CongruentTriangle.congruent165
#print axioms CongruentTriangle.congruent_rank2ez
#print axioms CongruentTriangle.congruent166
#print axioms CongruentTriangle.congruent_rank2fa
#print axioms CongruentTriangle.congruent167
#print axioms CongruentTriangle.congruent_rank2fb
#print axioms CongruentTriangle.congruent168
#print axioms CongruentTriangle.congruent_rank2fc
#print axioms CongruentTriangle.congruent169
#print axioms CongruentTriangle.congruent_rank2fd
#print axioms CongruentTriangle.congruent170
#print axioms CongruentTriangle.congruent_rank2fe
#print axioms CongruentTriangle.congruent171
#print axioms CongruentTriangle.congruent_rank2ff
#print axioms CongruentTriangle.congruent172
#print axioms CongruentTriangle.congruent_rank2fg
#print axioms CongruentTriangle.congruent173
#print axioms CongruentTriangle.congruent_rank2fh
#print axioms CongruentTriangle.congruent174
#print axioms CongruentTriangle.congruent_rank2fi
#print axioms CongruentTriangle.congruent175
#print axioms CongruentTriangle.congruent_rank2fj
#print axioms CongruentTriangle.congruent176
#print axioms CongruentTriangle.congruent_rank2fk
#print axioms CongruentTriangle.congruent177
#print axioms CongruentTriangle.congruent_rank2fl
#print axioms CongruentTriangle.congruent178
#print axioms CongruentTriangle.congruent_rank2fm
#print axioms CongruentTriangle.congruent179
#print axioms CongruentTriangle.congruent_rank2fn
#print axioms CongruentTriangle.congruent180
#print axioms CongruentTriangle.congruent_rank2fo
#print axioms CongruentTriangle.congruent181
#print axioms CongruentTriangle.congruent_rank2fp
#print axioms CongruentTriangle.congruent182
#print axioms CongruentTriangle.congruent_rank2fq
#print axioms CongruentTriangle.congruent183
#print axioms CongruentTriangle.congruent_rank2fr
#print axioms CongruentTriangle.congruent184
#print axioms CongruentTriangle.congruent_rank2fs
#print axioms CongruentTriangle.congruent185
#print axioms CongruentTriangle.congruent_rank2ft
#print axioms CongruentTriangle.congruent186
#print axioms CongruentTriangle.congruent_rank2fu
#print axioms CongruentTriangle.congruent187
#print axioms CongruentTriangle.congruent_rank2fv
#print axioms CongruentTriangle.congruent188
#print axioms CongruentTriangle.congruent_rank2fw
#print axioms CongruentTriangle.congruent189
#print axioms CongruentTriangle.congruent_rank2fx
#print axioms CongruentTriangle.congruent190
#print axioms CongruentTriangle.congruent_rank2fy
#print axioms CongruentTriangle.congruent191
#print axioms CongruentTriangle.congruent_rank2fz
#print axioms CongruentTriangle.congruent192
#print axioms CongruentTriangle.congruent_rank2ga
#print axioms CongruentTriangle.congruent193
#print axioms CongruentTriangle.congruent_rank2gb
#print axioms CongruentTriangle.congruent194
#print axioms CongruentTriangle.congruent_rank2gc
#print axioms CongruentTriangle.congruent195
#print axioms CongruentTriangle.congruent_rank2gd
#print axioms CongruentTriangle.congruent196
#print axioms CongruentTriangle.congruent_rank2ge
#print axioms CongruentTriangle.congruent197
#print axioms CongruentTriangle.congruent_rank2gf
#print axioms CongruentTriangle.congruent198
#print axioms CongruentTriangle.congruent_rank2gg
#print axioms CongruentTriangle.congruent199
#print axioms CongruentTriangle.congruent_rank2gh
#print axioms CongruentTriangle.congruent200
#print axioms CongruentTriangle.congruent_rank2gi
#print axioms CongruentTriangle.congruent201
#print axioms CongruentTriangle.congruent_rank2gj
#print axioms CongruentTriangle.congruent202
#print axioms CongruentTriangle.congruent_rank2gk
#print axioms CongruentTriangle.congruent203
#print axioms CongruentTriangle.congruent_rank2gl
#print axioms CongruentTriangle.congruent204
#print axioms CongruentTriangle.congruent_rank2gm
#print axioms CongruentTriangle.congruent205
#print axioms CongruentTriangle.congruent_rank2gn
#print axioms CongruentTriangle.congruent206
#print axioms CongruentTriangle.congruent_rank2go
#print axioms CongruentTriangle.congruent207
#print axioms CongruentTriangle.congruent_rank2gp
#print axioms CongruentTriangle.congruent208
#print axioms CongruentTriangle.congruent_rank2gq
#print axioms CongruentTriangle.congruent209
#print axioms CongruentTriangle.congruent_rank2gr
#print axioms CongruentTriangle.congruent210
#print axioms CongruentTriangle.congruent_rank2gs
#print axioms CongruentTriangle.congruent211
#print axioms CongruentTriangle.congruent_rank2gt
#print axioms CongruentTriangle.congruent212
#print axioms CongruentTriangle.congruent_rank2gu
#print axioms CongruentTriangle.congruent213
#print axioms CongruentTriangle.congruent_rank2gv
#print axioms CongruentTriangle.congruent214
#print axioms CongruentTriangle.congruent_rank2gw
#print axioms CongruentTriangle.congruent215
#print axioms CongruentTriangle.congruent_rank2gx
#print axioms CongruentTriangle.congruent216
#print axioms CongruentTriangle.congruent_rank2gy
#print axioms CongruentTriangle.congruent217
#print axioms CongruentTriangle.congruent_rank2gz
#print axioms CongruentTriangle.congruent218
#print axioms CongruentTriangle.congruent_rank2ha
#print axioms CongruentTriangle.congruent219
#print axioms CongruentTriangle.congruent_rank2hb
#print axioms CongruentTriangle.congruent220
#print axioms CongruentTriangle.congruent_rank2hc
#print axioms CongruentTriangle.congruent221
#print axioms CongruentTriangle.congruent_rank2hd
#print axioms CongruentTriangle.congruent222
#print axioms CongruentTriangle.congruent_rank2he
#print axioms CongruentTriangle.congruent223
#print axioms CongruentTriangle.congruent_rank2hf
#print axioms CongruentTriangle.congruent224
#print axioms CongruentTriangle.congruent_rank2hg
#print axioms CongruentTriangle.congruent225
#print axioms CongruentTriangle.congruent_rank2hh
#print axioms CongruentTriangle.congruent226
#print axioms CongruentTriangle.congruent_rank2hi
#print axioms CongruentTriangle.congruent227
#print axioms CongruentTriangle.congruent_rank2hj
#print axioms CongruentTriangle.congruent228
#print axioms CongruentTriangle.congruent_rank2hk
#print axioms CongruentTriangle.congruent229
#print axioms CongruentTriangle.congruent_rank2hl
#print axioms CongruentTriangle.congruent230
#print axioms CongruentTriangle.congruent_rank2hm
#print axioms CongruentTriangle.congruent231
#print axioms CongruentTriangle.congruent_rank2hn
#print axioms CongruentTriangle.congruent232
#print axioms CongruentTriangle.congruent_rank2ho
#print axioms CongruentTriangle.congruent233
#print axioms CongruentTriangle.congruent_rank2hp
#print axioms CongruentTriangle.congruent234
#print axioms CongruentTriangle.congruent_rank2hq
#print axioms CongruentTriangle.congruent235
#print axioms CongruentTriangle.congruent_rank2hr
#print axioms CongruentTriangle.congruent236
#print axioms CongruentTriangle.congruent_rank2hs
#print axioms CongruentTriangle.congruent237
#print axioms CongruentTriangle.congruent_rank2ht
#print axioms CongruentTriangle.congruent238
#print axioms CongruentTriangle.congruent_rank2hu
#print axioms CongruentTriangle.congruent239
#print axioms CongruentTriangle.congruent_rank2hv
#print axioms CongruentTriangle.congruent240
#print axioms CongruentTriangle.congruent_rank2hw
#print axioms CongruentTriangle.congruent241
#print axioms CongruentTriangle.congruent_rank2hx
#print axioms CongruentTriangle.congruent242
#print axioms CongruentTriangle.congruent_rank2hy
#print axioms CongruentTriangle.congruent243
#print axioms CongruentTriangle.congruent_rank2hz
#print axioms CongruentTriangle.congruent244
#print axioms CongruentTriangle.congruent_rank2ia
#print axioms CongruentTriangle.congruent245
#print axioms CongruentTriangle.congruent_rank2ib
#print axioms CongruentTriangle.congruent246
#print axioms CongruentTriangle.congruent_rank2ic
#print axioms CongruentTriangle.congruent247
#print axioms CongruentTriangle.congruent_rank2id
#print axioms CongruentTriangle.congruent248
#print axioms CongruentTriangle.congruent_rank2ie
#print axioms CongruentTriangle.congruent249
#print axioms CongruentTriangle.congruent_rank2if
#print axioms CongruentTriangle.congruent250
#print axioms CongruentTriangle.congruent_rank2ig
#print axioms CongruentTriangle.congruent251
#print axioms CongruentTriangle.congruent_rank2ih
#print axioms CongruentTriangle.congruent252
#print axioms CongruentTriangle.congruent_rank2ii
#print axioms CongruentTriangle.congruent253
#print axioms CongruentTriangle.congruent_rank2ij
#print axioms CongruentTriangle.congruent254
#print axioms CongruentTriangle.congruent_rank2ik
#print axioms CongruentTriangle.congruent255
#print axioms CongruentTriangle.congruent_rank2il
#print axioms CongruentTriangle.congruent256
#print axioms CongruentTriangle.congruent_rank2im
#print axioms CongruentTriangle.congruent257
#print axioms CongruentTriangle.congruent_rank2in
#print axioms CongruentTriangle.congruent258
#print axioms CongruentTriangle.congruent_rank2io
#print axioms CongruentTriangle.congruent259
#print axioms CongruentTriangle.congruent_rank2ip
#print axioms CongruentTriangle.congruent260
#print axioms CongruentTriangle.congruent_rank2iq
#print axioms CongruentTriangle.congruent261
#print axioms CongruentTriangle.congruent_rank2ir
#print axioms CongruentTriangle.congruent262
#print axioms CongruentTriangle.congruent_rank2is
#print axioms CongruentTriangle.congruent263
#print axioms CongruentTriangle.congruent_rank2it
#print axioms CongruentTriangle.congruent264
#print axioms CongruentTriangle.congruent_rank2iu
#print axioms CongruentTriangle.congruent265
#print axioms CongruentTriangle.congruent_rank2iv
#print axioms CongruentTriangle.congruent266
#print axioms CongruentTriangle.congruent_rank2iw
#print axioms CongruentTriangle.congruent267
#print axioms CongruentTriangle.congruent_rank2ix
#print axioms CongruentTriangle.congruent268
#print axioms CongruentTriangle.congruent_rank2iy
#print axioms CongruentTriangle.congruent269
#print axioms CongruentTriangle.congruent_rank2iz
#print axioms CongruentTriangle.congruent270
#print axioms CongruentTriangle.congruent_rank2ja
#print axioms CongruentTriangle.congruent271
#print axioms CongruentTriangle.congruent_rank2jb
#print axioms CongruentTriangle.congruent272
#print axioms CongruentTriangle.congruent_rank2jc
#print axioms CongruentTriangle.congruent273
#print axioms CongruentTriangle.congruent_rank2jd
#print axioms CongruentTriangle.congruent274
#print axioms CongruentTriangle.congruent_rank2je
#print axioms CongruentTriangle.congruent275
#print axioms CongruentTriangle.congruent_rank2jf
#print axioms CongruentTriangle.congruent276
#print axioms CongruentTriangle.congruent_rank2jg
#print axioms CongruentTriangle.congruent277
#print axioms CongruentTriangle.congruent_rank2jh
#print axioms CongruentTriangle.congruent278
#print axioms CongruentTriangle.congruent_rank2ji
#print axioms CongruentTriangle.congruent279
#print axioms CongruentTriangle.congruent_rank2jj
#print axioms CongruentTriangle.congruent280
#print axioms CongruentTriangle.congruent_rank2jk
#print axioms CongruentTriangle.congruent281
#print axioms CongruentTriangle.congruent_rank2jl
#print axioms CongruentTriangle.congruent282
#print axioms CongruentTriangle.congruent_rank2jm
#print axioms CongruentTriangle.congruent283
#print axioms CongruentTriangle.congruent_rank2jn
#print axioms CongruentTriangle.congruent284
#print axioms CongruentTriangle.congruent_rank2jo
#print axioms CongruentTriangle.congruent285
#print axioms CongruentTriangle.congruent_rank2jp
#print axioms CongruentTriangle.congruent286
#print axioms CongruentTriangle.congruent_rank2jq
#print axioms CongruentTriangle.congruent287
#print axioms CongruentTriangle.congruent_rank2jr
#print axioms CongruentTriangle.congruent288
#print axioms CongruentTriangle.congruent_rank2js
#print axioms CongruentTriangle.congruent289
#print axioms CongruentTriangle.congruent_rank2jt
#print axioms CongruentTriangle.congruent290
#print axioms CongruentTriangle.congruent_rank2ju
#print axioms CongruentTriangle.congruent291
#print axioms CongruentTriangle.congruent_rank2jv
#print axioms CongruentTriangle.congruent292
#print axioms CongruentTriangle.congruent_rank2jw
#print axioms CongruentTriangle.congruent293
#print axioms CongruentTriangle.congruent_rank2jx
#print axioms CongruentTriangle.congruent294
#print axioms CongruentTriangle.congruent_rank2jy
#print axioms CongruentTriangle.congruent295
#print axioms CongruentTriangle.congruent_rank2jz
#print axioms CongruentTriangle.congruent296
#print axioms CongruentTriangle.congruent_rank2ka
#print axioms CongruentTriangle.congruent297
#print axioms CongruentTriangle.congruent_rank2kb
#print axioms CongruentTriangle.congruent298
#print axioms CongruentTriangle.congruent_rank2kc
#print axioms CongruentTriangle.congruent299
#print axioms CongruentTriangle.congruent_rank2kd
#print axioms CongruentTriangle.congruent300
#print axioms CongruentTriangle.congruent_rank2ke
#print axioms CongruentTriangle.congruent301
#print axioms CongruentTriangle.congruent_rank2kf
#print axioms CongruentTriangle.congruent302
#print axioms CongruentTriangle.congruent_rank2kg
#print axioms CongruentTriangle.congruent303
#print axioms CongruentTriangle.congruent_rank2kh
#print axioms CongruentTriangle.congruent304
#print axioms CongruentTriangle.congruent_rank2ki
#print axioms CongruentTriangle.congruent305
#print axioms CongruentTriangle.congruent_rank2kj
#print axioms CongruentTriangle.congruent306
#print axioms CongruentTriangle.congruent_rank2kk
#print axioms CongruentTriangle.congruent307
#print axioms CongruentTriangle.congruent_rank2kl
#print axioms CongruentTriangle.congruent308
#print axioms CongruentTriangle.congruent_rank2km
#print axioms CongruentTriangle.congruent309
#print axioms CongruentTriangle.congruent_rank2kn
#print axioms CongruentTriangle.congruent310
#print axioms CongruentTriangle.congruent_rank2ko
#print axioms CongruentTriangle.congruent311
#print axioms CongruentTriangle.congruent_rank2kp
#print axioms CongruentTriangle.congruent312
#print axioms CongruentTriangle.congruent_rank2kq
#print axioms CongruentTriangle.congruent313
#print axioms CongruentTriangle.congruent_rank2kr
#print axioms CongruentTriangle.congruent314
#print axioms CongruentTriangle.congruent_rank2ks
#print axioms CongruentTriangle.congruent315
#print axioms CongruentTriangle.congruent_rank2kt
#print axioms CongruentTriangle.congruent316
#print axioms CongruentTriangle.congruent_rank2ku
#print axioms CongruentTriangle.congruent317
#print axioms CongruentTriangle.congruent_rank2kv
#print axioms CongruentTriangle.congruent318
#print axioms CongruentTriangle.congruent_rank2kw
#print axioms CongruentTriangle.congruent319
#print axioms CongruentTriangle.congruent_rank2kx
#print axioms CongruentTriangle.congruent320
#print axioms CongruentTriangle.congruent_rank2ky
#print axioms CongruentTriangle.congruent321
#print axioms CongruentTriangle.congruent_rank2kz
#print axioms CongruentTriangle.congruent322
#print axioms CongruentTriangle.congruent_rank2la
#print axioms CongruentTriangle.congruent323
#print axioms CongruentTriangle.congruent_rank2lb
#print axioms CongruentTriangle.congruent324
#print axioms CongruentTriangle.congruent_rank2lc
#print axioms CongruentTriangle.congruent325
#print axioms CongruentTriangle.congruent_rank2ld
#print axioms CongruentTriangle.congruent326
#print axioms CongruentTriangle.congruent_rank2le
#print axioms CongruentTriangle.congruent327
#print axioms CongruentTriangle.congruent_rank2lf
#print axioms CongruentTriangle.congruent328
#print axioms CongruentTriangle.congruent_rank2lg
#print axioms CongruentTriangle.congruent329
#print axioms CongruentTriangle.congruent_rank2lh
#print axioms CongruentTriangle.congruent330
#print axioms CongruentTriangle.congruent_rank2li
#print axioms CongruentTriangle.congruent331
#print axioms CongruentTriangle.congruent_rank2lj
#print axioms CongruentTriangle.congruent332
#print axioms CongruentTriangle.congruent_rank2lk
#print axioms CongruentTriangle.congruent333
#print axioms CongruentTriangle.congruent_rank2ll
#print axioms CongruentTriangle.congruent334
#print axioms CongruentTriangle.congruent_rank2lm
#print axioms CongruentTriangle.congruent335
#print axioms CongruentTriangle.congruent_rank2ln
#print axioms CongruentTriangle.congruent336
#print axioms CongruentTriangle.congruent_rank2lo
#print axioms CongruentTriangle.congruent337
#print axioms CongruentTriangle.congruent_rank2lp
#print axioms CongruentTriangle.congruent338
#print axioms CongruentTriangle.congruent_rank2lq
#print axioms CongruentTriangle.congruent339
#print axioms CongruentTriangle.congruent_rank2lr
#print axioms CongruentTriangle.congruent340
#print axioms CongruentTriangle.congruent_rank2ls
#print axioms CongruentTriangle.congruent341
#print axioms CongruentTriangle.congruent_rank2lt
#print axioms CongruentTriangle.congruent342
#print axioms CongruentTriangle.congruent_rank2lu
#print axioms CongruentTriangle.congruent343
#print axioms CongruentTriangle.congruent_rank2lv
#print axioms CongruentTriangle.congruent344
#print axioms CongruentTriangle.congruent_rank2lw
#print axioms CongruentTriangle.congruent345
#print axioms CongruentTriangle.congruent_rank2lx
#print axioms CongruentTriangle.congruent346
#print axioms CongruentTriangle.congruent_rank2ly
#print axioms CongruentTriangle.congruent347
#print axioms CongruentTriangle.congruent_rank2lz
#print axioms CongruentTriangle.congruent348
#print axioms CongruentTriangle.congruent_rank2ma
#print axioms CongruentTriangle.congruent349
#print axioms CongruentTriangle.congruent_rank2mb
#print axioms CongruentTriangle.congruent350
#print axioms CongruentTriangle.congruent_rank2mc
#print axioms CongruentTriangle.congruent351
#print axioms CongruentTriangle.congruent_rank2md
#print axioms CongruentTriangle.congruent352
#print axioms CongruentTriangle.congruent_rank2me
#print axioms CongruentTriangle.congruent353
#print axioms CongruentTriangle.congruent_rank2mf
#print axioms CongruentTriangle.congruent354
#print axioms CongruentTriangle.congruent_rank2mg
#print axioms CongruentTriangle.congruent355
#print axioms CongruentTriangle.congruent_rank2mh
#print axioms CongruentTriangle.congruent356
#print axioms CongruentTriangle.congruent_rank2mi
#print axioms CongruentTriangle.congruent357
#print axioms CongruentTriangle.congruent_rank2mj
#print axioms CongruentTriangle.congruent358
#print axioms CongruentTriangle.congruent_rank2mk
#print axioms CongruentTriangle.congruent359
#print axioms CongruentTriangle.congruent_rank2ml
#print axioms CongruentTriangle.congruent360
#print axioms CongruentTriangle.congruent_rank2mm
#print axioms CongruentTriangle.congruent361
#print axioms CongruentTriangle.congruent_rank2mn
#print axioms CongruentTriangle.congruent362
#print axioms CongruentTriangle.congruent_rank2mo
#print axioms CongruentTriangle.congruent363
#print axioms CongruentTriangle.congruent_rank2mp
#print axioms CongruentTriangle.congruent364
#print axioms CongruentTriangle.congruent_rank2mq
#print axioms CongruentTriangle.congruent365
#print axioms CongruentTriangle.congruent_rank2mr
#print axioms CongruentTriangle.congruent366
#print axioms CongruentTriangle.congruent_rank2ms
#print axioms CongruentTriangle.congruent367
#print axioms CongruentTriangle.congruent_rank2mt
#print axioms CongruentTriangle.congruent368
#print axioms CongruentTriangle.congruent_rank2mu
#print axioms CongruentTriangle.congruent369
#print axioms CongruentTriangle.congruent_rank2mv
#print axioms CongruentTriangle.congruent370
#print axioms CongruentTriangle.congruent_rank2mw
#print axioms CongruentTriangle.congruent371
#print axioms CongruentTriangle.congruent_rank2mx
#print axioms CongruentTriangle.congruent372
#print axioms CongruentTriangle.congruent_rank2my
#print axioms CongruentTriangle.congruent373
#print axioms CongruentTriangle.congruent_rank2mz
#print axioms CongruentTriangle.congruent374
#print axioms CongruentTriangle.congruent_rank2na
#print axioms CongruentTriangle.congruent375
#print axioms CongruentTriangle.congruent_rank2nb
#print axioms CongruentTriangle.congruent376
#print axioms CongruentTriangle.congruent_rank2nc
#print axioms CongruentTriangle.congruent377
#print axioms CongruentTriangle.congruent_rank2nd
#print axioms CongruentTriangle.congruent378
#print axioms CongruentTriangle.congruent_rank2ne
#print axioms CongruentTriangle.congruent379
#print axioms CongruentTriangle.congruent_rank2nf
#print axioms CongruentTriangle.congruent380
#print axioms CongruentTriangle.congruent_rank2ng
#print axioms CongruentTriangle.congruent381
#print axioms CongruentTriangle.congruent_rank2nh
#print axioms CongruentTriangle.congruent382
#print axioms CongruentTriangle.congruent_rank2ni
#print axioms CongruentTriangle.congruent383
#print axioms CongruentTriangle.congruent_rank2nj
#print axioms CongruentTriangle.congruent384
#print axioms CongruentTriangle.congruent_rank2nk
#print axioms CongruentTriangle.congruent385
#print axioms CongruentTriangle.congruent_rank2nl
#print axioms CongruentTriangle.congruent386
#print axioms CongruentTriangle.congruent_rank2nm
#print axioms CongruentTriangle.congruent387
#print axioms CongruentTriangle.congruent_rank2nn
#print axioms CongruentTriangle.congruent388
#print axioms CongruentTriangle.congruent_rank2no
#print axioms CongruentTriangle.congruent389
#print axioms CongruentTriangle.congruent_rank2np
#print axioms CongruentTriangle.congruent390
#print axioms CongruentTriangle.congruent_rank2nq
#print axioms CongruentTriangle.congruent391
#print axioms CongruentTriangle.congruent_rank2nr
#print axioms CongruentTriangle.congruent392
#print axioms CongruentTriangle.congruent_rank2ns
#print axioms CongruentTriangle.congruent393
#print axioms CongruentTriangle.congruent_rank2nt
#print axioms CongruentTriangle.congruent394
#print axioms CongruentTriangle.congruent_rank2nu
#print axioms CongruentTriangle.congruent395
#print axioms CongruentTriangle.congruent_rank2nv
#print axioms CongruentTriangle.congruent396
#print axioms CongruentTriangle.congruent_rank2nw
#print axioms CongruentTriangle.congruent397
#print axioms CongruentTriangle.congruent_rank2nx
#print axioms CongruentTriangle.congruent398
#print axioms CongruentTriangle.congruent_rank2ny
#print axioms CongruentTriangle.congruent399
#print axioms CongruentTriangle.congruent_rank2nz
#print axioms CongruentTriangle.congruent400
#print axioms CongruentTriangle.congruent_rank2oa
#print axioms CongruentTriangle.congruent401
#print axioms CongruentTriangle.congruent_rank2ob
#print axioms CongruentTriangle.congruent402
#print axioms CongruentTriangle.congruent_rank2oc
#print axioms CongruentTriangle.congruent403
#print axioms CongruentTriangle.congruent_rank2od
#print axioms CongruentTriangle.congruent404
#print axioms CongruentTriangle.congruent_rank2oe
#print axioms CongruentTriangle.congruent405
#print axioms CongruentTriangle.congruent_rank2of
#print axioms CongruentTriangle.congruent406
#print axioms CongruentTriangle.congruent_rank2og
#print axioms CongruentTriangle.congruent407
#print axioms CongruentTriangle.congruent_rank2oh
#print axioms CongruentTriangle.congruent408
#print axioms CongruentTriangle.congruent_rank2oi
#print axioms CongruentTriangle.congruent409
#print axioms CongruentTriangle.congruent_rank2oj
#print axioms CongruentTriangle.congruent410
#print axioms CongruentTriangle.congruent_rank2ok
#print axioms CongruentTriangle.congruent411
#print axioms CongruentTriangle.congruent_rank2ol
#print axioms CongruentTriangle.congruent412
#print axioms CongruentTriangle.congruent_rank2om
#print axioms CongruentTriangle.congruent413
#print axioms CongruentTriangle.congruent_rank2on
#print axioms CongruentTriangle.congruent414
#print axioms CongruentTriangle.congruent_rank2oo
#print axioms CongruentTriangle.congruent415
#print axioms CongruentTriangle.congruent_rank2op
#print axioms CongruentTriangle.congruent416
#print axioms CongruentTriangle.congruent_rank2oq
#print axioms CongruentTriangle.congruent417
#print axioms CongruentTriangle.congruent_rank2or
#print axioms CongruentTriangle.congruent418
#print axioms CongruentTriangle.congruent_rank2os
#print axioms CongruentTriangle.congruent419
#print axioms CongruentTriangle.congruent_rank2ot
#print axioms CongruentTriangle.congruent420
#print axioms CongruentTriangle.congruent_rank2ou
#print axioms CongruentTriangle.congruent421
#print axioms CongruentTriangle.congruent_rank2ov
#print axioms CongruentTriangle.congruent422
#print axioms CongruentTriangle.congruent_rank2ow
#print axioms CongruentTriangle.congruent423
#print axioms CongruentTriangle.congruent_rank2ox
#print axioms CongruentTriangle.congruent424
#print axioms CongruentTriangle.congruent_rank2oy
#print axioms CongruentTriangle.congruent425
#print axioms CongruentTriangle.congruent_rank2oz
#print axioms CongruentTriangle.congruent426
#print axioms CongruentTriangle.congruent_rank2pa
#print axioms CongruentTriangle.congruent427
#print axioms CongruentTriangle.congruent_rank2pb
#print axioms CongruentTriangle.congruent428
#print axioms CongruentTriangle.congruent_rank2pc
#print axioms CongruentTriangle.congruent429
#print axioms CongruentTriangle.congruent_rank2pd
#print axioms CongruentTriangle.congruent430
#print axioms CongruentTriangle.congruent_rank2pe
#print axioms CongruentTriangle.congruent431
#print axioms CongruentTriangle.congruent_rank2pf
#print axioms CongruentTriangle.congruent432
#print axioms CongruentTriangle.congruent_rank2pg
#print axioms CongruentTriangle.congruent433
#print axioms CongruentTriangle.congruent_rank2ph
#print axioms CongruentTriangle.congruent434
#print axioms CongruentTriangle.congruent_rank2pi
#print axioms CongruentTriangle.congruent435
#print axioms CongruentTriangle.congruent_rank2pj
#print axioms CongruentTriangle.congruent436
#print axioms CongruentTriangle.congruent_rank2pk
#print axioms CongruentTriangle.congruent437
#print axioms CongruentTriangle.congruent_rank2pl
#print axioms CongruentTriangle.congruent438
#print axioms CongruentTriangle.congruent_rank2pm
#print axioms CongruentTriangle.congruent439
#print axioms CongruentTriangle.congruent_rank2pn
#print axioms CongruentTriangle.congruent440
#print axioms CongruentTriangle.congruent_rank2po
#print axioms CongruentTriangle.congruent441
#print axioms CongruentTriangle.congruent_rank2pp
#print axioms CongruentTriangle.congruent442
#print axioms CongruentTriangle.congruent_rank2pq
#print axioms CongruentTriangle.congruent443
#print axioms CongruentTriangle.congruent_rank2pr
#print axioms CongruentTriangle.congruent444
#print axioms CongruentTriangle.congruent_rank2ps
#print axioms CongruentTriangle.congruent445
#print axioms CongruentTriangle.congruent_rank2pt
#print axioms CongruentTriangle.congruent446
#print axioms CongruentTriangle.congruent_rank2pu
#print axioms CongruentTriangle.congruent447
#print axioms CongruentTriangle.congruent_rank2pv
#print axioms CongruentTriangle.congruent448
#print axioms CongruentTriangle.congruent_rank2pw
#print axioms CongruentTriangle.congruent449
#print axioms CongruentTriangle.congruent_rank2px
#print axioms CongruentTriangle.congruent450
#print axioms CongruentTriangle.congruent_rank2py
#print axioms CongruentTriangle.congruent451
#print axioms CongruentTriangle.congruent_rank2pz
#print axioms CongruentTriangle.congruent452
#print axioms CongruentTriangle.congruent_rank2qa
#print axioms CongruentTriangle.congruent453
#print axioms CongruentTriangle.congruent_rank2qb
#print axioms CongruentTriangle.congruent454
#print axioms CongruentTriangle.congruent_rank2qc
#print axioms CongruentTriangle.congruent455
#print axioms CongruentTriangle.congruent_rank2qd
#print axioms CongruentTriangle.congruent456
#print axioms CongruentTriangle.congruent_rank2qe
#print axioms CongruentTriangle.congruent457
#print axioms CongruentTriangle.congruent_rank2qf
#print axioms CongruentTriangle.congruent458
#print axioms CongruentTriangle.congruent_rank2qg
#print axioms CongruentTriangle.congruent459
#print axioms CongruentTriangle.congruent_rank2qh
#print axioms CongruentTriangle.congruent460
#print axioms CongruentTriangle.congruent_rank2qi
#print axioms CongruentTriangle.congruent461
#print axioms CongruentTriangle.congruent_rank2qj
#print axioms CongruentTriangle.congruent462
#print axioms CongruentTriangle.congruent_rank2qk
#print axioms CongruentTriangle.congruent463
#print axioms CongruentTriangle.congruent_rank2ql
#print axioms CongruentTriangle.congruent464
#print axioms CongruentTriangle.congruent_rank2qm
#print axioms CongruentTriangle.congruent465
#print axioms CongruentTriangle.congruent_rank2qn
#print axioms CongruentTriangle.congruent466
#print axioms CongruentTriangle.congruent_rank2qo
#print axioms CongruentTriangle.congruent467
#print axioms CongruentTriangle.congruent_rank2qp
#print axioms CongruentTriangle.congruent468
#print axioms CongruentTriangle.congruent_rank2qq
#print axioms CongruentTriangle.congruent469
#print axioms CongruentTriangle.congruent_rank2qr
#print axioms CongruentTriangle.congruent470
#print axioms CongruentTriangle.congruent_rank2qs
#print axioms CongruentTriangle.congruent471
#print axioms CongruentTriangle.congruent_rank2qt
#print axioms CongruentTriangle.congruent472
#print axioms CongruentTriangle.congruent_rank2qu
#print axioms CongruentTriangle.congruent473
#print axioms CongruentTriangle.congruent_rank2qv
#print axioms CongruentTriangle.congruent474
#print axioms CongruentTriangle.congruent_rank2qw
#print axioms CongruentTriangle.congruent475
#print axioms CongruentTriangle.congruent_rank2qx
#print axioms CongruentTriangle.congruent476
#print axioms CongruentTriangle.congruent_rank2qy
#print axioms CongruentTriangle.congruent477
#print axioms CongruentTriangle.congruent_rank2qz
#print axioms CongruentTriangle.congruent478
#print axioms CongruentTriangle.congruent_rank2ra
#print axioms CongruentTriangle.congruent479
#print axioms CongruentTriangle.congruent_rank2rb
#print axioms CongruentTriangle.congruent480
#print axioms CongruentTriangle.congruent_rank2rc
#print axioms CongruentTriangle.congruent481
#print axioms CongruentTriangle.congruent_rank2rd
#print axioms CongruentTriangle.congruent482
#print axioms CongruentTriangle.congruent_rank2re
#print axioms CongruentTriangle.congruent483
#print axioms CongruentTriangle.congruent_rank2rf
#print axioms CongruentTriangle.congruent484
#print axioms CongruentTriangle.congruent_rank2rg
#print axioms CongruentTriangle.congruent485
#print axioms CongruentTriangle.congruent_rank2rh
#print axioms CongruentTriangle.congruent486
#print axioms CongruentTriangle.congruent_rank2ri
#print axioms CongruentTriangle.congruent487
#print axioms CongruentTriangle.congruent_rank2rj
#print axioms CongruentTriangle.congruent488
#print axioms CongruentTriangle.congruent_rank2rk
#print axioms CongruentTriangle.congruent489
#print axioms CongruentTriangle.congruent_rank2rl
#print axioms CongruentTriangle.congruent490
#print axioms CongruentTriangle.congruent_rank2rm
#print axioms CongruentTriangle.congruent491
#print axioms CongruentTriangle.congruent_rank2rn
#print axioms CongruentTriangle.congruent492
#print axioms CongruentTriangle.congruent_rank2ro
#print axioms CongruentTriangle.congruent493
#print axioms CongruentTriangle.congruent_rank2rp
#print axioms CongruentTriangle.congruent494
#print axioms CongruentTriangle.congruent_rank2rq
#print axioms CongruentTriangle.congruent495
#print axioms CongruentTriangle.congruent_rank2rr
#print axioms CongruentTriangle.congruent496
#print axioms CongruentTriangle.congruent_rank2rs
#print axioms CongruentTriangle.congruent497
#print axioms CongruentTriangle.congruent_rank2rt
#print axioms CongruentTriangle.congruent498
#print axioms CongruentTriangle.congruent_rank2ru
#print axioms CongruentTriangle.congruent499
#print axioms CongruentTriangle.congruent_rank2rv
#print axioms CongruentTriangle.congruent500
#print axioms CongruentTriangle.congruent_rank2rw
#print axioms CongruentTriangle.congruent501
#print axioms CongruentTriangle.congruent_rank2rx
#print axioms CongruentTriangle.congruent502
#print axioms CongruentTriangle.congruent_rank2ry
#print axioms CongruentTriangle.congruent503
#print axioms CongruentTriangle.congruent_rank2rz
#print axioms CongruentTriangle.congruent504
#print axioms CongruentTriangle.congruent_rank2sa
#print axioms CongruentTriangle.congruent505
#print axioms CongruentTriangle.congruent_rank2sb
#print axioms CongruentTriangle.congruent506
#print axioms CongruentTriangle.congruent_rank2sc
#print axioms CongruentTriangle.congruent507
#print axioms CongruentTriangle.congruent_rank2sd
#print axioms CongruentTriangle.congruent508
#print axioms CongruentTriangle.congruent_rank2se
#print axioms CongruentTriangle.congruent509
#print axioms CongruentTriangle.congruent_rank2sf
#print axioms CongruentTriangle.congruent510
#print axioms CongruentTriangle.congruent_rank2sg
#print axioms CongruentTriangle.congruent511
#print axioms CongruentTriangle.congruent_rank2sh
#print axioms CongruentTriangle.congruent512
#print axioms CongruentTriangle.congruent_rank2si
#print axioms CongruentTriangle.congruent513
#print axioms CongruentTriangle.congruent_rank2sj
#print axioms CongruentTriangle.congruent514
#print axioms CongruentTriangle.congruent_rank2sk
#print axioms CongruentTriangle.congruent515
#print axioms CongruentTriangle.congruent_rank2sl
#print axioms CongruentTriangle.congruent516
#print axioms CongruentTriangle.congruent_rank2sm
#print axioms CongruentTriangle.congruent517
#print axioms CongruentTriangle.congruent_rank2sn
#print axioms CongruentTriangle.congruent518
#print axioms CongruentTriangle.congruent_rank2so
#print axioms CongruentTriangle.congruent519
#print axioms CongruentTriangle.congruent_rank2sp
#print axioms CongruentTriangle.congruent520
#print axioms CongruentTriangle.congruent_rank2sq
#print axioms CongruentTriangle.congruent521
#print axioms CongruentTriangle.congruent_rank2sr
#print axioms CongruentTriangle.congruent522
#print axioms CongruentTriangle.congruent_rank2ss
#print axioms CongruentTriangle.congruent523
#print axioms CongruentTriangle.congruent_rank2st
#print axioms CongruentTriangle.congruent524
#print axioms CongruentTriangle.congruent_rank2su
#print axioms CongruentTriangle.congruent525
#print axioms CongruentTriangle.congruent_rank2sv
#print axioms CongruentTriangle.congruent526
#print axioms CongruentTriangle.congruent_rank2sw
#print axioms CongruentTriangle.congruent527
#print axioms CongruentTriangle.congruent_rank2sx
#print axioms CongruentTriangle.congruent528
#print axioms CongruentTriangle.congruent_rank2sy
#print axioms CongruentTriangle.congruent529
#print axioms CongruentTriangle.congruent_rank2sz
#print axioms CongruentTriangle.congruent530
#print axioms CongruentTriangle.congruent_rank2ta
#print axioms CongruentTriangle.congruent531
#print axioms CongruentTriangle.congruent_rank2tb
#print axioms CongruentTriangle.congruent532
#print axioms CongruentTriangle.congruent_rank2tc
#print axioms CongruentTriangle.congruent533
#print axioms CongruentTriangle.congruent_rank2td
#print axioms CongruentTriangle.congruent534
#print axioms CongruentTriangle.congruent_rank2te
#print axioms CongruentTriangle.congruent535
#print axioms CongruentTriangle.congruent_rank2tf
#print axioms CongruentTriangle.congruent536
#print axioms CongruentTriangle.congruent_rank2tg
#print axioms CongruentTriangle.congruent537
#print axioms CongruentTriangle.congruent_rank2th
#print axioms CongruentTriangle.congruent538
#print axioms CongruentTriangle.congruent_rank2ti
#print axioms CongruentTriangle.congruent539
#print axioms CongruentTriangle.congruent_rank2tj
#print axioms CongruentTriangle.congruent540
#print axioms CongruentTriangle.congruent_rank2tk
#print axioms CongruentTriangle.congruent541
#print axioms CongruentTriangle.congruent_rank2tl
#print axioms CongruentTriangle.congruent542
#print axioms CongruentTriangle.congruent_rank2tm
#print axioms CongruentTriangle.congruent543
#print axioms CongruentTriangle.congruent_rank2tn
#print axioms CongruentTriangle.congruent544
#print axioms CongruentTriangle.congruent_rank2to
#print axioms CongruentTriangle.congruent545
#print axioms CongruentTriangle.congruent_rank2tp
#print axioms CongruentTriangle.congruent546
#print axioms CongruentTriangle.congruent_rank2tq
#print axioms CongruentTriangle.congruent547
#print axioms CongruentTriangle.congruent_rank2tr
#print axioms CongruentTriangle.congruent548
#print axioms CongruentTriangle.congruent_rank2ts
#print axioms CongruentTriangle.congruent549
#print axioms CongruentTriangle.congruent_rank2tt
#print axioms CongruentTriangle.congruent550
#print axioms CongruentTriangle.congruent_rank2tu
#print axioms CongruentTriangle.congruent551
#print axioms CongruentTriangle.congruent_rank2tv
#print axioms CongruentTriangle.congruent552
#print axioms CongruentTriangle.congruent_rank2tw
#print axioms CongruentTriangle.congruent553
#print axioms CongruentTriangle.congruent_rank2tx
#print axioms CongruentTriangle.congruent554
#print axioms CongruentTriangle.congruent_rank2ty
#print axioms CongruentTriangle.congruent555
#print axioms CongruentTriangle.congruent_rank2tz
#print axioms CongruentTriangle.congruent556
#print axioms CongruentTriangle.congruent_rank2ua
#print axioms CongruentTriangle.congruent557
#print axioms CongruentTriangle.congruent_rank2ub
#print axioms CongruentTriangle.congruent558
#print axioms CongruentTriangle.congruent_rank2uc
#print axioms CongruentTriangle.congruent559
#print axioms CongruentTriangle.congruent_rank2ud
#print axioms CongruentTriangle.congruent560
#print axioms CongruentTriangle.congruent_rank2ue
#print axioms CongruentTriangle.congruent561
#print axioms CongruentTriangle.congruent_rank2uf
#print axioms CongruentTriangle.congruent562
#print axioms CongruentTriangle.congruent_rank2ug
#print axioms CongruentTriangle.congruent563
#print axioms CongruentTriangle.congruent_rank2uh
#print axioms CongruentTriangle.congruent564
#print axioms CongruentTriangle.congruent_rank2ui
#print axioms CongruentTriangle.congruent565
#print axioms CongruentTriangle.congruent_rank2uj
#print axioms CongruentTriangle.congruent566
#print axioms CongruentTriangle.congruent_rank2uk
#print axioms CongruentTriangle.congruent567
#print axioms CongruentTriangle.congruent_rank2ul
#print axioms CongruentTriangle.congruent568
#print axioms CongruentTriangle.congruent_rank2um
#print axioms CongruentTriangle.congruent569
#print axioms CongruentTriangle.congruent_rank2un
#print axioms CongruentTriangle.congruent570
#print axioms CongruentTriangle.congruent_rank2uo
#print axioms CongruentTriangle.congruent571
#print axioms CongruentTriangle.congruent_rank2up
#print axioms CongruentTriangle.congruent572
#print axioms CongruentTriangle.congruent_rank2uq
#print axioms CongruentTriangle.congruent573
#print axioms CongruentTriangle.congruent_rank2ur
#print axioms CongruentTriangle.congruent574
#print axioms CongruentTriangle.congruent_rank2us
#print axioms CongruentTriangle.congruent575
#print axioms CongruentTriangle.congruent_rank2ut
#print axioms CongruentTriangle.congruent576
#print axioms CongruentTriangle.congruent_rank2uu
#print axioms CongruentTriangle.congruent577
#print axioms CongruentTriangle.congruent_rank2uv
#print axioms CongruentTriangle.congruent578
#print axioms CongruentTriangle.congruent_rank2uw
#print axioms CongruentTriangle.congruent579
#print axioms CongruentTriangle.congruent_rank2ux
#print axioms CongruentTriangle.congruent580
#print axioms CongruentTriangle.congruent_rank2uy
#print axioms CongruentTriangle.congruent581
#print axioms CongruentTriangle.congruent_rank2uz
#print axioms CongruentTriangle.congruent582
#print axioms CongruentTriangle.congruent_rank2va
#print axioms CongruentTriangle.congruent583
#print axioms CongruentTriangle.congruent_rank2vb
#print axioms CongruentTriangle.congruent584
#print axioms CongruentTriangle.congruent_rank2vc
#print axioms CongruentTriangle.congruent585
#print axioms CongruentTriangle.congruent_rank2vd
#print axioms CongruentTriangle.congruent586
#print axioms CongruentTriangle.congruent_rank2ve
#print axioms CongruentTriangle.congruent587
#print axioms CongruentTriangle.congruent_rank2vf
#print axioms CongruentTriangle.congruent588
#print axioms CongruentTriangle.congruent_rank2vg
#print axioms CongruentTriangle.congruent589
#print axioms CongruentTriangle.congruent_rank2vh
#print axioms CongruentTriangle.congruent590
#print axioms CongruentTriangle.congruent_rank2vi
#print axioms CongruentTriangle.congruent591
#print axioms CongruentTriangle.congruent_rank2vj
#print axioms CongruentTriangle.congruent592
#print axioms CongruentTriangle.congruent_rank2vk
#print axioms CongruentTriangle.congruent593
#print axioms CongruentTriangle.congruent_rank2vl
#print axioms CongruentTriangle.congruent594
#print axioms CongruentTriangle.congruent_rank2vm
#print axioms CongruentTriangle.congruent595
#print axioms CongruentTriangle.congruent_rank2vn
#print axioms CongruentTriangle.congruent596
#print axioms CongruentTriangle.congruent_rank2vo
#print axioms CongruentTriangle.congruent597
#print axioms CongruentTriangle.congruent_rank2vp
#print axioms CongruentTriangle.congruent598
#print axioms CongruentTriangle.congruent_rank2vq
#print axioms CongruentTriangle.congruent599
#print axioms CongruentTriangle.congruent_rank2vr
#print axioms CongruentTriangle.congruent600
#print axioms CongruentTriangle.congruent_rank2vs
#print axioms CongruentTriangle.congruent601
#print axioms CongruentTriangle.congruent_rank2vt
#print axioms CongruentTriangle.congruent602
#print axioms CongruentTriangle.congruent_rank2vu
#print axioms CongruentTriangle.congruent603
#print axioms CongruentTriangle.congruent_rank2vv
#print axioms CongruentTriangle.congruent604
#print axioms CongruentTriangle.congruent_rank2vw
#print axioms CongruentTriangle.congruent605
#print axioms CongruentTriangle.congruent_rank2vx
#print axioms CongruentTriangle.congruent606
#print axioms CongruentTriangle.congruent_rank2vy
#print axioms CongruentTriangle.congruent607
#print axioms CongruentTriangle.congruent_rank2vz
#print axioms CongruentTriangle.congruent608
#print axioms CongruentTriangle.congruent_rank2wa
#print axioms CongruentTriangle.congruent609
#print axioms CongruentTriangle.congruent_rank2wb
#print axioms CongruentTriangle.congruent610
#print axioms CongruentTriangle.congruent_rank2wc
#print axioms CongruentTriangle.congruent611
#print axioms CongruentTriangle.congruent_rank2wd
#print axioms CongruentTriangle.congruent612
#print axioms CongruentTriangle.congruent_rank2we
#print axioms CongruentTriangle.congruent613
#print axioms CongruentTriangle.congruent_rank2wf
#print axioms CongruentTriangle.congruent614
#print axioms CongruentTriangle.congruent_rank2wg
#print axioms CongruentTriangle.congruent615
#print axioms CongruentTriangle.congruent_rank2wh
#print axioms CongruentTriangle.congruent616
#print axioms CongruentTriangle.congruent_rank2wi
#print axioms CongruentTriangle.congruent617
#print axioms CongruentTriangle.congruent_rank2wj
#print axioms CongruentTriangle.congruent618
#print axioms CongruentTriangle.congruent_rank2wk
#print axioms CongruentTriangle.congruent619
#print axioms CongruentTriangle.congruent_rank2wl
#print axioms CongruentTriangle.congruent620
#print axioms CongruentTriangle.congruent_rank2wm
#print axioms CongruentTriangle.congruent621
#print axioms CongruentTriangle.congruent_rank2wn
#print axioms CongruentTriangle.congruent622
#print axioms CongruentTriangle.congruent_rank2wo
#print axioms CongruentTriangle.congruent623
#print axioms CongruentTriangle.congruent_rank2wp
#print axioms CongruentTriangle.congruent624
#print axioms CongruentTriangle.congruent_rank2wq
#print axioms CongruentTriangle.congruent625
#print axioms CongruentTriangle.congruent_rank2wr
#print axioms CongruentTriangle.congruent626
#print axioms CongruentTriangle.congruent_rank2ws
#print axioms CongruentTriangle.congruent627
#print axioms CongruentTriangle.congruent_rank2wt
#print axioms CongruentTriangle.congruent628
#print axioms CongruentTriangle.congruent_rank2wu
#print axioms CongruentTriangle.congruent629
#print axioms CongruentTriangle.congruent_rank2wv
#print axioms CongruentTriangle.congruent630
#print axioms CongruentTriangle.congruent_rank2ww
#print axioms CongruentTriangle.congruent631
#print axioms CongruentTriangle.congruent_rank2wx
#print axioms CongruentTriangle.congruent632
#print axioms CongruentTriangle.congruent_rank2wy
#print axioms CongruentTriangle.congruent633
#print axioms CongruentTriangle.congruent_rank2wz
#print axioms CongruentTriangle.congruent634
#print axioms CongruentTriangle.congruent_rank2xa
#print axioms CongruentTriangle.congruent635
#print axioms CongruentTriangle.congruent_rank2xb
#print axioms CongruentTriangle.congruent636
#print axioms CongruentTriangle.congruent_rank2xc
#print axioms CongruentTriangle.congruent637
#print axioms CongruentTriangle.congruent_rank2xd
#print axioms CongruentTriangle.congruent638
#print axioms CongruentTriangle.congruent_rank2xe
#print axioms CongruentTriangle.congruent639
#print axioms CongruentTriangle.congruent_rank2xf
#print axioms CongruentTriangle.congruent640
#print axioms CongruentTriangle.congruent_rank2xg
#print axioms CongruentTriangle.congruent641
#print axioms CongruentTriangle.congruent_rank2xh
#print axioms CongruentTriangle.congruent642
#print axioms CongruentTriangle.congruent_rank2xi
#print axioms CongruentTriangle.congruent643
#print axioms CongruentTriangle.congruent_rank2xj
#print axioms CongruentTriangle.congruent644
#print axioms CongruentTriangle.congruent_rank2xk
#print axioms CongruentTriangle.congruent645
#print axioms CongruentTriangle.congruent_rank2xl
#print axioms CongruentTriangle.congruent646
#print axioms CongruentTriangle.congruent_rank2xm
#print axioms CongruentTriangle.congruent647
#print axioms CongruentTriangle.congruent_rank2xn
#print axioms CongruentTriangle.congruent648
#print axioms CongruentTriangle.congruent_rank2xo
#print axioms CongruentTriangle.congruent649
#print axioms CongruentTriangle.congruent_rank2xp
#print axioms CongruentTriangle.congruent650
#print axioms CongruentTriangle.congruent_rank2xq
#print axioms CongruentTriangle.congruent651
#print axioms CongruentTriangle.congruent_rank2xr
#print axioms CongruentTriangle.congruent652
#print axioms CongruentTriangle.congruent_rank2xs
#print axioms CongruentTriangle.congruent653
#print axioms CongruentTriangle.congruent_rank2xt
#print axioms CongruentTriangle.congruent654
#print axioms CongruentTriangle.congruent_rank2xu
#print axioms CongruentTriangle.congruent655
#print axioms CongruentTriangle.congruent_rank2xv
#print axioms CongruentTriangle.congruent656
#print axioms CongruentTriangle.congruent_rank2xw
#print axioms CongruentTriangle.congruent657
#print axioms CongruentTriangle.congruent_rank2xx
#print axioms CongruentTriangle.congruent658
#print axioms CongruentTriangle.congruent_rank2xy
#print axioms CongruentTriangle.congruent659
#print axioms CongruentTriangle.congruent_rank2xz
#print axioms CongruentTriangle.congruent660
#print axioms CongruentTriangle.congruent_rank2ya
#print axioms CongruentTriangle.congruent661
#print axioms CongruentTriangle.congruent_rank2yb
#print axioms CongruentTriangle.congruent662
#print axioms CongruentTriangle.congruent_rank2yc
#print axioms CongruentTriangle.congruent663
#print axioms CongruentTriangle.congruent_rank2yd
#print axioms CongruentTriangle.congruent664
#print axioms CongruentTriangle.congruent_rank2ye
#print axioms CongruentTriangle.congruent665
#print axioms CongruentTriangle.congruent_rank2yf
#print axioms CongruentTriangle.congruent666
#print axioms CongruentTriangle.congruent_rank2yg
#print axioms CongruentTriangle.congruent667
#print axioms CongruentTriangle.congruent_rank2yh
#print axioms CongruentTriangle.congruent668
#print axioms CongruentTriangle.congruent_rank2yi
#print axioms CongruentTriangle.congruent669
#print axioms CongruentTriangle.congruent_rank2yj
#print axioms CongruentTriangle.congruent670
#print axioms CongruentTriangle.congruent_rank2yk
#print axioms CongruentTriangle.congruent671
#print axioms CongruentTriangle.congruent_rank2yl
#print axioms CongruentTriangle.congruent672
#print axioms CongruentTriangle.congruent_rank2ym
#print axioms CongruentTriangle.congruent673
#print axioms CongruentTriangle.congruent_rank2yn
#print axioms CongruentTriangle.congruent674
#print axioms CongruentTriangle.congruent_rank2yo
#print axioms CongruentTriangle.congruent675
#print axioms CongruentTriangle.congruent_rank2yp
#print axioms CongruentTriangle.congruent676
#print axioms CongruentTriangle.congruent_rank2yq
#print axioms CongruentTriangle.congruent677
#print axioms CongruentTriangle.congruent_rank2yr
#print axioms CongruentTriangle.congruent678
#print axioms CongruentTriangle.congruent_rank2ys
#print axioms CongruentTriangle.congruent679
#print axioms CongruentTriangle.congruent_rank2yt
#print axioms CongruentTriangle.congruent680
#print axioms CongruentTriangle.congruent_rank2yu
#print axioms CongruentTriangle.congruent681
#print axioms CongruentTriangle.congruent_rank2yv
#print axioms CongruentTriangle.congruent682
#print axioms CongruentTriangle.congruent_rank2yw
#print axioms CongruentTriangle.congruent683
#print axioms CongruentTriangle.congruent_rank2yx
#print axioms CongruentTriangle.congruent684
#print axioms CongruentTriangle.congruent_rank2yy
#print axioms CongruentTriangle.congruent685
#print axioms CongruentTriangle.congruent_rank2yz
#print axioms CongruentTriangle.congruent686
#print axioms CongruentTriangle.congruent_rank2za
#print axioms CongruentTriangle.congruent687
#print axioms CongruentTriangle.congruent_rank2zb
#print axioms CongruentTriangle.congruent688
#print axioms CongruentTriangle.congruent_rank2zc
#print axioms CongruentTriangle.congruent689
#print axioms CongruentTriangle.congruent_rank2zd
#print axioms CongruentTriangle.congruent690
#print axioms CongruentTriangle.congruent_rank2ze
#print axioms CongruentTriangle.congruent691
#print axioms CongruentTriangle.congruent_rank2zf
#print axioms CongruentTriangle.congruent692
#print axioms CongruentTriangle.congruent_rank2zg
#print axioms CongruentTriangle.congruent693
#print axioms CongruentTriangle.congruent_rank2zh
#print axioms CongruentTriangle.congruent694
#print axioms CongruentTriangle.congruent_rank2zi
#print axioms CongruentTriangle.congruent695
#print axioms CongruentTriangle.congruent_rank2zj
#print axioms CongruentTriangle.congruent696
#print axioms CongruentTriangle.congruent_rank2zk
#print axioms CongruentTriangle.congruent697
#print axioms CongruentTriangle.congruent_rank2zl
#print axioms CongruentTriangle.congruent698
#print axioms CongruentTriangle.congruent_rank2zm
#print axioms CongruentTriangle.congruent699
#print axioms CongruentTriangle.congruent_rank2zn
#print axioms CongruentTriangle.congruent700
#print axioms CongruentTriangle.congruent_rank2zo
#print axioms CongruentTriangle.congruent701
#print axioms CongruentTriangle.congruent_rank2zp
#print axioms CongruentTriangle.congruent702
#print axioms CongruentTriangle.congruent_rank2zq
#print axioms CongruentTriangle.congruent703
#print axioms CongruentTriangle.congruent_rank2zr
#print axioms CongruentTriangle.congruent704
#print axioms CongruentTriangle.congruent_rank2zs
#print axioms CongruentTriangle.congruent705
#print axioms CongruentTriangle.congruent_rank2zt
#print axioms CongruentTriangle.congruent706
#print axioms CongruentTriangle.congruent_rank2zu
#print axioms CongruentTriangle.congruent707
#print axioms CongruentTriangle.congruent_rank2zv
#print axioms CongruentTriangle.congruent708
#print axioms CongruentTriangle.congruent_rank2zw
#print axioms CongruentTriangle.congruent709
#print axioms CongruentTriangle.congruent_rank2zx
#print axioms CongruentTriangle.congruent710
#print axioms CongruentTriangle.congruent_rank2zy
#print axioms CongruentTriangle.congruent711
#print axioms CongruentTriangle.congruent_rank2zz
#print axioms CongruentTriangle.congruent712
#print axioms CongruentTriangle.congruent_rank2zza
#print axioms CongruentTriangle.congruent713
#print axioms CongruentTriangle.congruent_rank2zzb
#print axioms CongruentTriangle.congruent714
#print axioms CongruentTriangle.congruent_rank2zzc
#print axioms CongruentTriangle.congruent715
#print axioms CongruentTriangle.congruent_rank2zzd
#print axioms CongruentTriangle.congruent716
#print axioms CongruentTriangle.congruent_rank2zze
#print axioms CongruentTriangle.congruent717
#print axioms CongruentTriangle.congruent_rank2zzf
#print axioms CongruentTriangle.congruent718
#print axioms CongruentTriangle.congruent_rank2zzg
#print axioms CongruentTriangle.congruent719
#print axioms CongruentTriangle.congruent_rank2zzh
#print axioms CongruentTriangle.congruent720
#print axioms CongruentTriangle.congruent_rank2zzi
#print axioms CongruentTriangle.congruent721
#print axioms CongruentTriangle.congruent_rank2zzj
#print axioms CongruentTriangle.congruent722
#print axioms CongruentTriangle.congruent_rank2zzk
#print axioms CongruentTriangle.congruent723
#print axioms CongruentTriangle.congruent_rank2zzl
#print axioms CongruentTriangle.congruent724
#print axioms CongruentTriangle.congruent_rank2zzm
#print axioms CongruentTriangle.congruent725
#print axioms CongruentTriangle.congruent_rank2zzn
#print axioms CongruentTriangle.congruent726
#print axioms CongruentTriangle.congruent_rank2zzo
#print axioms CongruentTriangle.congruent727
#print axioms CongruentTriangle.congruent_rank2zzp
#print axioms CongruentTriangle.congruent728
#print axioms CongruentTriangle.congruent_rank2zzq
#print axioms CongruentTriangle.congruent729
#print axioms CongruentTriangle.congruent_rank2zzr
#print axioms CongruentTriangle.congruent730
#print axioms CongruentTriangle.congruent_rank2zzs
#print axioms CongruentTriangle.congruent731
#print axioms CongruentTriangle.congruent_rank2zzt
#print axioms CongruentTriangle.congruent732
#print axioms CongruentTriangle.congruent_rank2zzu
#print axioms CongruentTriangle.congruent733
#print axioms CongruentTriangle.congruent_rank2zzv
#print axioms CongruentTriangle.congruent734
#print axioms CongruentTriangle.congruent_rank2zzw
#print axioms CongruentTriangle.congruent735
#print axioms CongruentTriangle.congruent_rank2zzx
#print axioms CongruentTriangle.congruent736
#print axioms CongruentTriangle.congruent_rank2zzy
#print axioms CongruentTriangle.congruent737
#print axioms CongruentTriangle.congruent_rank2zzz
#print axioms CongruentTriangle.congruent738
#print axioms CongruentTriangle.congruent_rank2zzza
#print axioms CongruentTriangle.congruent739
#print axioms CongruentTriangle.congruent_rank2zzzb
#print axioms CongruentTriangle.congruent740
#print axioms CongruentTriangle.congruent_rank2zzzc
#print axioms CongruentTriangle.congruent741
#print axioms CongruentTriangle.congruent_rank2zzzd
#print axioms CongruentTriangle.congruent742
#print axioms CongruentTriangle.congruent_rank2zzze
#print axioms CongruentTriangle.congruent743
#print axioms CongruentTriangle.congruent_rank2zzzf
#print axioms CongruentTriangle.congruent744
#print axioms CongruentTriangle.congruent_rank2zzzg
#print axioms CongruentTriangle.congruent745
#print axioms CongruentTriangle.congruent_rank2zzzh
#print axioms CongruentTriangle.congruent746
#print axioms CongruentTriangle.congruent_rank2zzzi
#print axioms CongruentTriangle.congruent747
#print axioms CongruentTriangle.congruent_rank2zzzj
#print axioms CongruentTriangle.congruent748
#print axioms CongruentTriangle.congruent_rank2zzzk
#print axioms CongruentTriangle.congruent749
#print axioms CongruentTriangle.congruent_rank2zzzl
#print axioms CongruentTriangle.congruent750
#print axioms CongruentTriangle.congruent_rank2zzzm
#print axioms CongruentTriangle.congruent751
#print axioms CongruentTriangle.congruent_rank2zzzn
#print axioms CongruentTriangle.congruent752
#print axioms CongruentTriangle.congruent_rank2zzzo
#print axioms CongruentTriangle.congruent753
#print axioms CongruentTriangle.congruent_rank2zzzp
#print axioms CongruentTriangle.congruent754
#print axioms CongruentTriangle.congruent_rank2zzzq
#print axioms CongruentTriangle.congruent755
#print axioms CongruentTriangle.congruent_rank2zzzr
#print axioms CongruentTriangle.congruent756
#print axioms CongruentTriangle.congruent_rank2zzzs
#print axioms CongruentTriangle.congruent757
#print axioms CongruentTriangle.congruent_rank2zzzt
#print axioms CongruentTriangle.congruent758
#print axioms CongruentTriangle.congruent_rank2zzzu
#print axioms CongruentTriangle.congruent759
#print axioms CongruentTriangle.congruent_rank2zzzv
#print axioms CongruentTriangle.congruent760
#print axioms CongruentTriangle.congruent_rank2zzzw
#print axioms CongruentTriangle.congruent761
#print axioms CongruentTriangle.congruent_rank2zzzx
#print axioms CongruentTriangle.congruent762
#print axioms CongruentTriangle.congruent_rank2zzzy
#print axioms CongruentTriangle.congruent763
#print axioms CongruentTriangle.congruent_rank2zzzz
#print axioms CongruentTriangle.congruent764
#print axioms CongruentTriangle.congruent_rank2zzzza
#print axioms CongruentTriangle.congruent765
#print axioms CongruentTriangle.congruent_rank2zzzzb
#print axioms CongruentTriangle.congruent766
#print axioms CongruentTriangle.congruent_rank2zzzzc
#print axioms CongruentTriangle.congruent767
#print axioms CongruentTriangle.congruent_rank2zzzzd
#print axioms CongruentTriangle.congruent768
#print axioms CongruentTriangle.congruent_rank2zzzze
#print axioms CongruentTriangle.congruent769
#print axioms CongruentTriangle.congruent_rank2zzzzf
#print axioms CongruentTriangle.congruent770
#print axioms CongruentTriangle.congruent_rank2zzzzg
#print axioms CongruentTriangle.congruent771
#print axioms CongruentTriangle.congruent_rank2zzzzh
#print axioms CongruentTriangle.congruent772
#print axioms CongruentTriangle.congruent_rank2zzzzi
#print axioms CongruentTriangle.congruent773
#print axioms CongruentTriangle.congruent_rank2zzzzj
#print axioms CongruentTriangle.congruent774
#print axioms CongruentTriangle.congruent_rank2zzzzk
#print axioms CongruentTriangle.congruent775
#print axioms CongruentTriangle.congruent_rank2zzzzl
#print axioms CongruentTriangle.congruent776
#print axioms CongruentTriangle.congruent_rank2zzzzm
#print axioms CongruentTriangle.congruent777
#print axioms CongruentTriangle.congruent_rank2zzzzn
#print axioms CongruentTriangle.congruent778
#print axioms CongruentTriangle.congruent_rank2zzzzo
#print axioms CongruentTriangle.congruent779
#print axioms CongruentTriangle.congruent_rank2zzzzp
#print axioms CongruentTriangle.congruent780
#print axioms CongruentTriangle.congruent_rank2zzzzq
#print axioms CongruentTriangle.congruent781
#print axioms CongruentTriangle.congruent_rank2zzzzr
#print axioms CongruentTriangle.congruent782
#print axioms CongruentTriangle.congruent_rank2zzzzs
#print axioms CongruentTriangle.congruentHeeg1
#print axioms CongruentTriangle.congruent783
#print axioms CongruentTriangle.congruent_rank2zzzzt
#print axioms CongruentTriangle.congruent784
#print axioms CongruentTriangle.congruent_rank2zzzzu
#print axioms CongruentTriangle.congruent785
#print axioms CongruentTriangle.congruent_rank2zzzzv
#print axioms CongruentTriangle.congruent786
#print axioms CongruentTriangle.congruent_rank2zzzzw
#print axioms CongruentTriangle.congruent787
#print axioms CongruentTriangle.congruent_rank2zzzzx
#print axioms CongruentTriangle.congruent788
#print axioms CongruentTriangle.congruent_rank2zzzzy
#print axioms CongruentTriangle.congruent789
#print axioms CongruentTriangle.congruent_rank2zzzzz
#print axioms CongruentTriangle.congruent790
#print axioms CongruentTriangle.congruent_rank2zzzzza
#print axioms CongruentTriangle.congruent791
#print axioms CongruentTriangle.congruent_rank2zzzzzb
#print axioms CongruentTriangle.congruent792
#print axioms CongruentTriangle.congruent_rank2zzzzzc
#print axioms CongruentTriangle.congruent793
#print axioms CongruentTriangle.congruent_rank2zzzzzd
#print axioms CongruentTriangle.congruent794
#print axioms CongruentTriangle.congruent_rank2zzzzze
#print axioms CongruentTriangle.congruent795
#print axioms CongruentTriangle.congruent_rank2zzzzzf
#print axioms CongruentTriangle.congruent796
#print axioms CongruentTriangle.congruent_rank2zzzzzg
#print axioms CongruentTriangle.congruent797
#print axioms CongruentTriangle.congruent_rank2zzzzzh
#print axioms CongruentTriangle.congruent798
#print axioms CongruentTriangle.congruent_rank2zzzzzi
#print axioms CongruentTriangle.congruent799
#print axioms CongruentTriangle.congruent_rank2zzzzzj
#print axioms CongruentTriangle.congruent800
#print axioms CongruentTriangle.congruent_rank2zzzzzk
#print axioms CongruentTriangle.congruent801
#print axioms CongruentTriangle.congruent_rank2zzzzzl
#print axioms CongruentTriangle.congruent802
#print axioms CongruentTriangle.congruent_rank2zzzzzm
#print axioms CongruentTriangle.congruent803
#print axioms CongruentTriangle.congruent_rank2zzzzzn
#print axioms CongruentTriangle.congruent804
#print axioms CongruentTriangle.congruent_rank2zzzzzo
#print axioms CongruentTriangle.congruent805
#print axioms CongruentTriangle.congruent_rank2zzzzzp

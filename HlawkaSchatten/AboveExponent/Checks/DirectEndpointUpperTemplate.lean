module
public import HlawkaSchatten.AboveExponent.Checks.DirectCoefficientFrame
/-! Exact original direct endpoint tail, preserving all bounds and reads. -/
@[expose] public section
namespace HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
def prefixBounds (B : Fin 1083 → RatBounds) (i : Fin 754) : RatBounds := B ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩
def tailNodes (B : Fin 1083 → RatBounds) (Dq : ℚ) : List Node := [
  ⟨.rational (3 / 10), B ⟨754, by decide⟩⟩,
  ⟨.rational (7 / 10), B ⟨755, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨756, by decide⟩⟩,
  ⟨.copy 756, B ⟨757, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨758, by decide⟩⟩,
  ⟨.copy 758, B ⟨759, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨760, by decide⟩⟩,
  ⟨.copy 760, B ⟨761, by decide⟩⟩,
  ⟨.divide 761 0, B ⟨762, by decide⟩⟩,
  ⟨.mul 759 762, B ⟨763, by decide⟩⟩,
  ⟨.realPower 757 763 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨764, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨765, by decide⟩⟩,
  ⟨.copy 765, B ⟨766, by decide⟩⟩,
  ⟨.negate 766, B ⟨767, by decide⟩⟩,
  ⟨.add 0 767, B ⟨768, by decide⟩⟩,
  ⟨.copy 754, B ⟨769, by decide⟩⟩,
  ⟨.realPower 769 0 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨770, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨771, by decide⟩⟩,
  ⟨.copy 771, B ⟨772, by decide⟩⟩,
  ⟨.negate 770, B ⟨773, by decide⟩⟩,
  ⟨.add 772 773, B ⟨774, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨775, by decide⟩⟩,
  ⟨.copy 775, B ⟨776, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨777, by decide⟩⟩,
  ⟨.copy 777, B ⟨778, by decide⟩⟩,
  ⟨.divide 778 0, B ⟨779, by decide⟩⟩,
  ⟨.mul 776 779, B ⟨780, by decide⟩⟩,
  ⟨.realPower 774 780 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨781, by decide⟩⟩,
  ⟨.copy 754, B ⟨782, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨783, by decide⟩⟩,
  ⟨.copy 783, B ⟨784, by decide⟩⟩,
  ⟨.divide 784 781, B ⟨785, by decide⟩⟩,
  ⟨.mul 782 785, B ⟨786, by decide⟩⟩,
  ⟨.mul 764 32, B ⟨787, by decide⟩⟩,
  ⟨.negate 787, B ⟨788, by decide⟩⟩,
  ⟨.add 786 788, B ⟨789, by decide⟩⟩,
  ⟨.rational (7 / 4), B ⟨790, by decide⟩⟩,
  ⟨.square 768, B ⟨791, by decide⟩⟩,
  ⟨.copy 790, B ⟨792, by decide⟩⟩,
  ⟨.mul 792 791, B ⟨793, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨794, by decide⟩⟩,
  ⟨.copy 794, B ⟨795, by decide⟩⟩,
  ⟨.negate 795, B ⟨796, by decide⟩⟩,
  ⟨.add 0 796, B ⟨797, by decide⟩⟩,
  ⟨.realPower 32 797 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨798, by decide⟩⟩,
  ⟨.mul 793 798, B ⟨799, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨800, by decide⟩⟩,
  ⟨.copy 800, B ⟨801, by decide⟩⟩,
  ⟨.divide 801 0, B ⟨802, by decide⟩⟩,
  ⟨.mul 799 802, B ⟨803, by decide⟩⟩,
  ⟨.rational (6 / 1), B ⟨804, by decide⟩⟩,
  ⟨.copy 804, B ⟨805, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨806, by decide⟩⟩,
  ⟨.copy 806, B ⟨807, by decide⟩⟩,
  ⟨.divide 807 805, B ⟨808, by decide⟩⟩,
  ⟨.mul 768 808, B ⟨809, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨810, by decide⟩⟩,
  ⟨.copy 810, B ⟨811, by decide⟩⟩,
  ⟨.negate 811, B ⟨812, by decide⟩⟩,
  ⟨.add 0 812, B ⟨813, by decide⟩⟩,
  ⟨.realPower 32 813 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨814, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨815, by decide⟩⟩,
  ⟨.copy 815, B ⟨816, by decide⟩⟩,
  ⟨.mul 816 814, B ⟨817, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨818, by decide⟩⟩,
  ⟨.copy 818, B ⟨819, by decide⟩⟩,
  ⟨.negate 819, B ⟨820, by decide⟩⟩,
  ⟨.add 0 820, B ⟨821, by decide⟩⟩,
  ⟨.realPower 786 821 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨822, by decide⟩⟩,
  ⟨.add 817 822, B ⟨823, by decide⟩⟩,
  ⟨.mul 809 823, B ⟨824, by decide⟩⟩,
  ⟨.maximum 803 824, B ⟨825, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨826, by decide⟩⟩,
  ⟨.copy 826, B ⟨827, by decide⟩⟩,
  ⟨.mul 827 0, B ⟨828, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨829, by decide⟩⟩,
  ⟨.copy 829, B ⟨830, by decide⟩⟩,
  ⟨.negate 830, B ⟨831, by decide⟩⟩,
  ⟨.add 828 831, B ⟨832, by decide⟩⟩,
  ⟨.realPower 781 832 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨833, by decide⟩⟩,
  ⟨.mul 46 833, B ⟨834, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨835, by decide⟩⟩,
  ⟨.copy 835, B ⟨836, by decide⟩⟩,
  ⟨.divide 836 834, B ⟨837, by decide⟩⟩,
  ⟨.mul 825 837, B ⟨838, by decide⟩⟩,
  ⟨.rational (17 / 14), B ⟨839, by decide⟩⟩,
  ⟨.copy 839, B ⟨840, by decide⟩⟩,
  ⟨.mul 838 840, B ⟨841, by decide⟩⟩,
  ⟨.realPower 46 768 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨842, by decide⟩⟩,
  ⟨.copy 754, B ⟨843, by decide⟩⟩,
  ⟨.mul 842 843, B ⟨844, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨845, by decide⟩⟩,
  ⟨.copy 845, B ⟨846, by decide⟩⟩,
  ⟨.mul 846 32, B ⟨847, by decide⟩⟩,
  ⟨.negate 847, B ⟨848, by decide⟩⟩,
  ⟨.add 844 848, B ⟨849, by decide⟩⟩,
  ⟨.mul 764 46, B ⟨850, by decide⟩⟩,
  ⟨.copy 754, B ⟨851, by decide⟩⟩,
  ⟨.realPower 851 768 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨852, by decide⟩⟩,
  ⟨.mul 850 852, B ⟨853, by decide⟩⟩,
  ⟨.realPower 32 768 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨854, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨855, by decide⟩⟩,
  ⟨.copy 855, B ⟨856, by decide⟩⟩,
  ⟨.mul 856 854, B ⟨857, by decide⟩⟩,
  ⟨.negate 857, B ⟨858, by decide⟩⟩,
  ⟨.add 853 858, B ⟨859, by decide⟩⟩,
  ⟨.copy 754, B ⟨860, by decide⟩⟩,
  ⟨.realPower 860 0 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨861, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨862, by decide⟩⟩,
  ⟨.copy 862, B ⟨863, by decide⟩⟩,
  ⟨.negate 861, B ⟨864, by decide⟩⟩,
  ⟨.add 863 864, B ⟨865, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨866, by decide⟩⟩,
  ⟨.copy 866, B ⟨867, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨868, by decide⟩⟩,
  ⟨.copy 868, B ⟨869, by decide⟩⟩,
  ⟨.divide 869 0, B ⟨870, by decide⟩⟩,
  ⟨.mul 867 870, B ⟨871, by decide⟩⟩,
  ⟨.realPower 865 871 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨872, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨873, by decide⟩⟩,
  ⟨.copy 873, B ⟨874, by decide⟩⟩,
  ⟨.negate 872, B ⟨875, by decide⟩⟩,
  ⟨.add 874 875, B ⟨876, by decide⟩⟩,
  ⟨.mul 842 876, B ⟨877, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨878, by decide⟩⟩,
  ⟨.copy 878, B ⟨879, by decide⟩⟩,
  ⟨.divide 879 861, B ⟨880, by decide⟩⟩,
  ⟨.mul 877 880, B ⟨881, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨882, by decide⟩⟩,
  ⟨.copy 882, B ⟨883, by decide⟩⟩,
  ⟨.negate 842, B ⟨884, by decide⟩⟩,
  ⟨.add 883 884, B ⟨885, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨886, by decide⟩⟩,
  ⟨.copy 886, B ⟨887, by decide⟩⟩,
  ⟨.divide 887 861, B ⟨888, by decide⟩⟩,
  ⟨.mul 885 888, B ⟨889, by decide⟩⟩,
  ⟨.add 881 889, B ⟨890, by decide⟩⟩,
  ⟨.mul 32 46, B ⟨891, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨892, by decide⟩⟩,
  ⟨.copy 892, B ⟨893, by decide⟩⟩,
  ⟨.divide 893 860, B ⟨894, by decide⟩⟩,
  ⟨.mul 891 894, B ⟨895, by decide⟩⟩,
  ⟨.realPower 895 768 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨896, by decide⟩⟩,
  ⟨.mul 32 872, B ⟨897, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨898, by decide⟩⟩,
  ⟨.copy 898, B ⟨899, by decide⟩⟩,
  ⟨.divide 899 860, B ⟨900, by decide⟩⟩,
  ⟨.mul 897 900, B ⟨901, by decide⟩⟩,
  ⟨.realPower 872 768 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨902, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨903, by decide⟩⟩,
  ⟨.copy 903, B ⟨904, by decide⟩⟩,
  ⟨.negate 902, B ⟨905, by decide⟩⟩,
  ⟨.add 904 905, B ⟨906, by decide⟩⟩,
  ⟨.mul 46 906, B ⟨907, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨908, by decide⟩⟩,
  ⟨.copy 908, B ⟨909, by decide⟩⟩,
  ⟨.divide 909 861, B ⟨910, by decide⟩⟩,
  ⟨.mul 907 910, B ⟨911, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨912, by decide⟩⟩,
  ⟨.copy 912, B ⟨913, by decide⟩⟩,
  ⟨.negate 46, B ⟨914, by decide⟩⟩,
  ⟨.add 913 914, B ⟨915, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨916, by decide⟩⟩,
  ⟨.copy 916, B ⟨917, by decide⟩⟩,
  ⟨.divide 917 861, B ⟨918, by decide⟩⟩,
  ⟨.mul 915 918, B ⟨919, by decide⟩⟩,
  ⟨.add 911 919, B ⟨920, by decide⟩⟩,
  ⟨.mul 764 32, B ⟨921, by decide⟩⟩,
  ⟨.mul 921 46, B ⟨922, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨923, by decide⟩⟩,
  ⟨.copy 923, B ⟨924, by decide⟩⟩,
  ⟨.divide 924 860, B ⟨925, by decide⟩⟩,
  ⟨.mul 922 925, B ⟨926, by decide⟩⟩,
  ⟨.negate 926, B ⟨927, by decide⟩⟩,
  ⟨.add 920 927, B ⟨928, by decide⟩⟩,
  ⟨.mul 764 901, B ⟨929, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨930, by decide⟩⟩,
  ⟨.copy 930, B ⟨931, by decide⟩⟩,
  ⟨.negate 929, B ⟨932, by decide⟩⟩,
  ⟨.add 931 932, B ⟨933, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨934, by decide⟩⟩,
  ⟨.copy 934, B ⟨935, by decide⟩⟩,
  ⟨.negate 935, B ⟨936, by decide⟩⟩,
  ⟨.add 0 936, B ⟨937, by decide⟩⟩,
  ⟨.realPower 860 937 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨938, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨939, by decide⟩⟩,
  ⟨.copy 939, B ⟨940, by decide⟩⟩,
  ⟨.divide 940 928, B ⟨941, by decide⟩⟩,
  ⟨.mul 938 941, B ⟨942, by decide⟩⟩,
  ⟨.negate 896, B ⟨943, by decide⟩⟩,
  ⟨.add 890 943, B ⟨944, by decide⟩⟩,
  ⟨.square 944, B ⟨945, by decide⟩⟩,
  ⟨.mul 942 945, B ⟨946, by decide⟩⟩,
  ⟨.square 933, B ⟨947, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨948, by decide⟩⟩,
  ⟨.copy 948, B ⟨949, by decide⟩⟩,
  ⟨.divide 949 947, B ⟨950, by decide⟩⟩,
  ⟨.mul 946 950, B ⟨951, by decide⟩⟩,
  ⟨.copy 755, B ⟨952, by decide⟩⟩,
  ⟨.realPower 952 0 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨953, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨954, by decide⟩⟩,
  ⟨.copy 954, B ⟨955, by decide⟩⟩,
  ⟨.negate 953, B ⟨956, by decide⟩⟩,
  ⟨.add 955 956, B ⟨957, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨958, by decide⟩⟩,
  ⟨.copy 958, B ⟨959, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨960, by decide⟩⟩,
  ⟨.copy 960, B ⟨961, by decide⟩⟩,
  ⟨.divide 961 0, B ⟨962, by decide⟩⟩,
  ⟨.mul 959 962, B ⟨963, by decide⟩⟩,
  ⟨.realPower 957 963 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨964, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨965, by decide⟩⟩,
  ⟨.copy 965, B ⟨966, by decide⟩⟩,
  ⟨.negate 964, B ⟨967, by decide⟩⟩,
  ⟨.add 966 967, B ⟨968, by decide⟩⟩,
  ⟨.mul 842 968, B ⟨969, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨970, by decide⟩⟩,
  ⟨.copy 970, B ⟨971, by decide⟩⟩,
  ⟨.divide 971 953, B ⟨972, by decide⟩⟩,
  ⟨.mul 969 972, B ⟨973, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨974, by decide⟩⟩,
  ⟨.copy 974, B ⟨975, by decide⟩⟩,
  ⟨.negate 842, B ⟨976, by decide⟩⟩,
  ⟨.add 975 976, B ⟨977, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨978, by decide⟩⟩,
  ⟨.copy 978, B ⟨979, by decide⟩⟩,
  ⟨.divide 979 953, B ⟨980, by decide⟩⟩,
  ⟨.mul 977 980, B ⟨981, by decide⟩⟩,
  ⟨.add 973 981, B ⟨982, by decide⟩⟩,
  ⟨.mul 32 46, B ⟨983, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨984, by decide⟩⟩,
  ⟨.copy 984, B ⟨985, by decide⟩⟩,
  ⟨.divide 985 952, B ⟨986, by decide⟩⟩,
  ⟨.mul 983 986, B ⟨987, by decide⟩⟩,
  ⟨.realPower 987 768 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨988, by decide⟩⟩,
  ⟨.mul 32 964, B ⟨989, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨990, by decide⟩⟩,
  ⟨.copy 990, B ⟨991, by decide⟩⟩,
  ⟨.divide 991 952, B ⟨992, by decide⟩⟩,
  ⟨.mul 989 992, B ⟨993, by decide⟩⟩,
  ⟨.realPower 964 768 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨994, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨995, by decide⟩⟩,
  ⟨.copy 995, B ⟨996, by decide⟩⟩,
  ⟨.negate 994, B ⟨997, by decide⟩⟩,
  ⟨.add 996 997, B ⟨998, by decide⟩⟩,
  ⟨.mul 46 998, B ⟨999, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨1000, by decide⟩⟩,
  ⟨.copy 1000, B ⟨1001, by decide⟩⟩,
  ⟨.divide 1001 953, B ⟨1002, by decide⟩⟩,
  ⟨.mul 999 1002, B ⟨1003, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨1004, by decide⟩⟩,
  ⟨.copy 1004, B ⟨1005, by decide⟩⟩,
  ⟨.negate 46, B ⟨1006, by decide⟩⟩,
  ⟨.add 1005 1006, B ⟨1007, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨1008, by decide⟩⟩,
  ⟨.copy 1008, B ⟨1009, by decide⟩⟩,
  ⟨.divide 1009 953, B ⟨1010, by decide⟩⟩,
  ⟨.mul 1007 1010, B ⟨1011, by decide⟩⟩,
  ⟨.add 1003 1011, B ⟨1012, by decide⟩⟩,
  ⟨.mul 764 32, B ⟨1013, by decide⟩⟩,
  ⟨.mul 1013 46, B ⟨1014, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨1015, by decide⟩⟩,
  ⟨.copy 1015, B ⟨1016, by decide⟩⟩,
  ⟨.divide 1016 952, B ⟨1017, by decide⟩⟩,
  ⟨.mul 1014 1017, B ⟨1018, by decide⟩⟩,
  ⟨.negate 1018, B ⟨1019, by decide⟩⟩,
  ⟨.add 1012 1019, B ⟨1020, by decide⟩⟩,
  ⟨.mul 764 993, B ⟨1021, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨1022, by decide⟩⟩,
  ⟨.copy 1022, B ⟨1023, by decide⟩⟩,
  ⟨.negate 1021, B ⟨1024, by decide⟩⟩,
  ⟨.add 1023 1024, B ⟨1025, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨1026, by decide⟩⟩,
  ⟨.copy 1026, B ⟨1027, by decide⟩⟩,
  ⟨.negate 1027, B ⟨1028, by decide⟩⟩,
  ⟨.add 0 1028, B ⟨1029, by decide⟩⟩,
  ⟨.realPower 952 1029 (shapeWitness,shapeWitness) (shapeWitness,shapeWitness), B ⟨1030, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨1031, by decide⟩⟩,
  ⟨.copy 1031, B ⟨1032, by decide⟩⟩,
  ⟨.divide 1032 1020, B ⟨1033, by decide⟩⟩,
  ⟨.mul 1030 1033, B ⟨1034, by decide⟩⟩,
  ⟨.negate 988, B ⟨1035, by decide⟩⟩,
  ⟨.add 982 1035, B ⟨1036, by decide⟩⟩,
  ⟨.square 1036, B ⟨1037, by decide⟩⟩,
  ⟨.mul 1034 1037, B ⟨1038, by decide⟩⟩,
  ⟨.square 1025, B ⟨1039, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨1040, by decide⟩⟩,
  ⟨.copy 1040, B ⟨1041, by decide⟩⟩,
  ⟨.divide 1041 1039, B ⟨1042, by decide⟩⟩,
  ⟨.mul 1038 1042, B ⟨1043, by decide⟩⟩,
  ⟨.maximum 951 1043, B ⟨1044, by decide⟩⟩,
  ⟨.rational Dq, B ⟨1045, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨1046, by decide⟩⟩,
  ⟨.divide 1046 749, B ⟨1047, by decide⟩⟩,
  ⟨.endpoint 1 true, B ⟨1048, by decide⟩⟩,
  ⟨.natPower 1048 2, B ⟨1049, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨1050, by decide⟩⟩,
  ⟨.mul 752 1050, B ⟨1051, by decide⟩⟩,
  ⟨.divide 1049 1051, B ⟨1052, by decide⟩⟩,
  ⟨.add 1047 1052, B ⟨1053, by decide⟩⟩,
  ⟨.sub 1045 1053, B ⟨1054, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨1055, by decide⟩⟩,
  ⟨.mul 752 1055, B ⟨1056, by decide⟩⟩,
  ⟨.endpoint 74 true, B ⟨1057, by decide⟩⟩,
  ⟨.natPower 1057 2, B ⟨1058, by decide⟩⟩,
  ⟨.divide 1058 1045, B ⟨1059, by decide⟩⟩,
  ⟨.sub 1056 1059, B ⟨1060, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨1061, by decide⟩⟩,
  ⟨.mul 1045 1061, B ⟨1062, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨1063, by decide⟩⟩,
  ⟨.divide 1063 1062, B ⟨1064, by decide⟩⟩,
  ⟨.rational (3 / 2), B ⟨1065, by decide⟩⟩,
  ⟨.divide 1065 753, B ⟨1066, by decide⟩⟩,
  ⟨.rational (2 / 1), B ⟨1067, by decide⟩⟩,
  ⟨.divide 1067 1060, B ⟨1068, by decide⟩⟩,
  ⟨.add 1066 1068, B ⟨1069, by decide⟩⟩,
  ⟨.rational (1 / 1), B ⟨1070, by decide⟩⟩,
  ⟨.divide 1070 1069, B ⟨1071, by decide⟩⟩,
  ⟨.minimum 1064 1071, B ⟨1072, by decide⟩⟩,
  ⟨.rational (4 / 1), B ⟨1073, by decide⟩⟩,
  ⟨.mul 103 1073, B ⟨1074, by decide⟩⟩,
  ⟨.endpoint 68 false, B ⟨1075, by decide⟩⟩,
  ⟨.mul 1074 1075, B ⟨1076, by decide⟩⟩,
  ⟨.mul 1076 1072, B ⟨1077, by decide⟩⟩,
  ⟨.endpoint 841 true, B ⟨1078, by decide⟩⟩,
  ⟨.sub 1077 1078, B ⟨1079, by decide⟩⟩,
  ⟨.endpoint 1044 true, B ⟨1080, by decide⟩⟩,
  ⟨.sub 1077 1080, B ⟨1081, by decide⟩⟩,
  ⟨.endpoint 32 true, B ⟨1082, by decide⟩⟩]
def skeleton (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) : List Node :=
  DirectCoefficientTemplate.skeleton (prefixBounds B) thetaQ ++ tailNodes B Dq
noncomputable def v754 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((3 / 10) : ℚ) : ℝ)
noncomputable def v755 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((7 / 10) : ℚ) : ℝ)
noncomputable def v756 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v757 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v756 B thetaQ Dq p tau mu)
noncomputable def v758 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v759 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v758 B thetaQ Dq p tau mu)
noncomputable def v760 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v761 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v760 B thetaQ Dq p tau mu)
noncomputable def v762 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v761 B thetaQ Dq p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
noncomputable def v763 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v759 B thetaQ Dq p tau mu) * (v762 B thetaQ Dq p tau mu)
noncomputable def v764 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v757 B thetaQ Dq p tau mu) ^ (v763 B thetaQ Dq p tau mu)
noncomputable def v765 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v766 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v765 B thetaQ Dq p tau mu)
noncomputable def v767 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v766 B thetaQ Dq p tau mu)
noncomputable def v768 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v767 B thetaQ Dq p tau mu)
noncomputable def v769 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v754 B thetaQ Dq p tau mu)
noncomputable def v770 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v769 B thetaQ Dq p tau mu) ^ (EndpointNormalizedModel541.v0 p tau mu)
noncomputable def v771 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v772 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v771 B thetaQ Dq p tau mu)
noncomputable def v773 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v770 B thetaQ Dq p tau mu)
noncomputable def v774 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v772 B thetaQ Dq p tau mu) + (v773 B thetaQ Dq p tau mu)
noncomputable def v775 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v776 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v775 B thetaQ Dq p tau mu)
noncomputable def v777 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v778 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v777 B thetaQ Dq p tau mu)
noncomputable def v779 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v778 B thetaQ Dq p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
noncomputable def v780 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v776 B thetaQ Dq p tau mu) * (v779 B thetaQ Dq p tau mu)
noncomputable def v781 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v774 B thetaQ Dq p tau mu) ^ (v780 B thetaQ Dq p tau mu)
noncomputable def v782 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v754 B thetaQ Dq p tau mu)
noncomputable def v783 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v784 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v783 B thetaQ Dq p tau mu)
noncomputable def v785 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v784 B thetaQ Dq p tau mu) / (v781 B thetaQ Dq p tau mu)
noncomputable def v786 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v782 B thetaQ Dq p tau mu) * (v785 B thetaQ Dq p tau mu)
noncomputable def v787 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v764 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v32 p tau mu)
noncomputable def v788 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v787 B thetaQ Dq p tau mu)
noncomputable def v789 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v786 B thetaQ Dq p tau mu) + (v788 B thetaQ Dq p tau mu)
noncomputable def v790 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((7 / 4) : ℚ) : ℝ)
noncomputable def v791 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v768 B thetaQ Dq p tau mu) ^ (2 : ℕ)
noncomputable def v792 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v790 B thetaQ Dq p tau mu)
noncomputable def v793 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v792 B thetaQ Dq p tau mu) * (v791 B thetaQ Dq p tau mu)
noncomputable def v794 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v795 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v794 B thetaQ Dq p tau mu)
noncomputable def v796 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v795 B thetaQ Dq p tau mu)
noncomputable def v797 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v796 B thetaQ Dq p tau mu)
noncomputable def v798 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) ^ (v797 B thetaQ Dq p tau mu)
noncomputable def v799 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v793 B thetaQ Dq p tau mu) * (v798 B thetaQ Dq p tau mu)
noncomputable def v800 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v801 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v800 B thetaQ Dq p tau mu)
noncomputable def v802 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v801 B thetaQ Dq p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
noncomputable def v803 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v799 B thetaQ Dq p tau mu) * (v802 B thetaQ Dq p tau mu)
noncomputable def v804 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((6 / 1) : ℚ) : ℝ)
noncomputable def v805 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v804 B thetaQ Dq p tau mu)
noncomputable def v806 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v807 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v806 B thetaQ Dq p tau mu)
noncomputable def v808 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v807 B thetaQ Dq p tau mu) / (v805 B thetaQ Dq p tau mu)
noncomputable def v809 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v768 B thetaQ Dq p tau mu) * (v808 B thetaQ Dq p tau mu)
noncomputable def v810 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v811 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v810 B thetaQ Dq p tau mu)
noncomputable def v812 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v811 B thetaQ Dq p tau mu)
noncomputable def v813 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v812 B thetaQ Dq p tau mu)
noncomputable def v814 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) ^ (v813 B thetaQ Dq p tau mu)
noncomputable def v815 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v816 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v815 B thetaQ Dq p tau mu)
noncomputable def v817 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v816 B thetaQ Dq p tau mu) * (v814 B thetaQ Dq p tau mu)
noncomputable def v818 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v819 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v818 B thetaQ Dq p tau mu)
noncomputable def v820 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v819 B thetaQ Dq p tau mu)
noncomputable def v821 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v820 B thetaQ Dq p tau mu)
noncomputable def v822 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v786 B thetaQ Dq p tau mu) ^ (v821 B thetaQ Dq p tau mu)
noncomputable def v823 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v817 B thetaQ Dq p tau mu) + (v822 B thetaQ Dq p tau mu)
noncomputable def v824 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v809 B thetaQ Dq p tau mu) * (v823 B thetaQ Dq p tau mu)
noncomputable def v825 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := max (v803 B thetaQ Dq p tau mu) (v824 B thetaQ Dq p tau mu)
noncomputable def v826 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v827 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v826 B thetaQ Dq p tau mu)
noncomputable def v828 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v827 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v0 p tau mu)
noncomputable def v829 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v830 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v829 B thetaQ Dq p tau mu)
noncomputable def v831 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v830 B thetaQ Dq p tau mu)
noncomputable def v832 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v828 B thetaQ Dq p tau mu) + (v831 B thetaQ Dq p tau mu)
noncomputable def v833 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v781 B thetaQ Dq p tau mu) ^ (v832 B thetaQ Dq p tau mu)
noncomputable def v834 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v46 p tau mu) * (v833 B thetaQ Dq p tau mu)
noncomputable def v835 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v836 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v835 B thetaQ Dq p tau mu)
noncomputable def v837 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v836 B thetaQ Dq p tau mu) / (v834 B thetaQ Dq p tau mu)
noncomputable def v838 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v825 B thetaQ Dq p tau mu) * (v837 B thetaQ Dq p tau mu)
noncomputable def v839 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((17 / 14) : ℚ) : ℝ)
noncomputable def v840 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v839 B thetaQ Dq p tau mu)
noncomputable def v841 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v838 B thetaQ Dq p tau mu) * (v840 B thetaQ Dq p tau mu)
noncomputable def v842 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v46 p tau mu) ^ (v768 B thetaQ Dq p tau mu)
noncomputable def v843 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v754 B thetaQ Dq p tau mu)
noncomputable def v844 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v842 B thetaQ Dq p tau mu) * (v843 B thetaQ Dq p tau mu)
noncomputable def v845 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v846 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v845 B thetaQ Dq p tau mu)
noncomputable def v847 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v846 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v32 p tau mu)
noncomputable def v848 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v847 B thetaQ Dq p tau mu)
noncomputable def v849 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v844 B thetaQ Dq p tau mu) + (v848 B thetaQ Dq p tau mu)
noncomputable def v850 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v764 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v46 p tau mu)
noncomputable def v851 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v754 B thetaQ Dq p tau mu)
noncomputable def v852 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v851 B thetaQ Dq p tau mu) ^ (v768 B thetaQ Dq p tau mu)
noncomputable def v853 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v850 B thetaQ Dq p tau mu) * (v852 B thetaQ Dq p tau mu)
noncomputable def v854 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) ^ (v768 B thetaQ Dq p tau mu)
noncomputable def v855 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v856 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v855 B thetaQ Dq p tau mu)
noncomputable def v857 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v856 B thetaQ Dq p tau mu) * (v854 B thetaQ Dq p tau mu)
noncomputable def v858 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v857 B thetaQ Dq p tau mu)
noncomputable def v859 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v853 B thetaQ Dq p tau mu) + (v858 B thetaQ Dq p tau mu)
noncomputable def v860 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v754 B thetaQ Dq p tau mu)
noncomputable def v861 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v860 B thetaQ Dq p tau mu) ^ (EndpointNormalizedModel541.v0 p tau mu)
noncomputable def v862 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v863 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v862 B thetaQ Dq p tau mu)
noncomputable def v864 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v861 B thetaQ Dq p tau mu)
noncomputable def v865 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v863 B thetaQ Dq p tau mu) + (v864 B thetaQ Dq p tau mu)
noncomputable def v866 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v867 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v866 B thetaQ Dq p tau mu)
noncomputable def v868 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v869 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v868 B thetaQ Dq p tau mu)
noncomputable def v870 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v869 B thetaQ Dq p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
noncomputable def v871 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v867 B thetaQ Dq p tau mu) * (v870 B thetaQ Dq p tau mu)
noncomputable def v872 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v865 B thetaQ Dq p tau mu) ^ (v871 B thetaQ Dq p tau mu)
noncomputable def v873 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v874 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v873 B thetaQ Dq p tau mu)
noncomputable def v875 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v872 B thetaQ Dq p tau mu)
noncomputable def v876 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v874 B thetaQ Dq p tau mu) + (v875 B thetaQ Dq p tau mu)
noncomputable def v877 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v842 B thetaQ Dq p tau mu) * (v876 B thetaQ Dq p tau mu)
noncomputable def v878 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v879 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v878 B thetaQ Dq p tau mu)
noncomputable def v880 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v879 B thetaQ Dq p tau mu) / (v861 B thetaQ Dq p tau mu)
noncomputable def v881 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v877 B thetaQ Dq p tau mu) * (v880 B thetaQ Dq p tau mu)
noncomputable def v882 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v883 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v882 B thetaQ Dq p tau mu)
noncomputable def v884 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v842 B thetaQ Dq p tau mu)
noncomputable def v885 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v883 B thetaQ Dq p tau mu) + (v884 B thetaQ Dq p tau mu)
noncomputable def v886 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v887 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v886 B thetaQ Dq p tau mu)
noncomputable def v888 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v887 B thetaQ Dq p tau mu) / (v861 B thetaQ Dq p tau mu)
noncomputable def v889 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v885 B thetaQ Dq p tau mu) * (v888 B thetaQ Dq p tau mu)
noncomputable def v890 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v881 B thetaQ Dq p tau mu) + (v889 B thetaQ Dq p tau mu)
noncomputable def v891 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) * (EndpointNormalizedModel541.v46 p tau mu)
noncomputable def v892 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v893 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v892 B thetaQ Dq p tau mu)
noncomputable def v894 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v893 B thetaQ Dq p tau mu) / (v860 B thetaQ Dq p tau mu)
noncomputable def v895 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v891 B thetaQ Dq p tau mu) * (v894 B thetaQ Dq p tau mu)
noncomputable def v896 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v895 B thetaQ Dq p tau mu) ^ (v768 B thetaQ Dq p tau mu)
noncomputable def v897 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) * (v872 B thetaQ Dq p tau mu)
noncomputable def v898 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v899 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v898 B thetaQ Dq p tau mu)
noncomputable def v900 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v899 B thetaQ Dq p tau mu) / (v860 B thetaQ Dq p tau mu)
noncomputable def v901 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v897 B thetaQ Dq p tau mu) * (v900 B thetaQ Dq p tau mu)
noncomputable def v902 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v872 B thetaQ Dq p tau mu) ^ (v768 B thetaQ Dq p tau mu)
noncomputable def v903 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v904 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v903 B thetaQ Dq p tau mu)
noncomputable def v905 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v902 B thetaQ Dq p tau mu)
noncomputable def v906 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v904 B thetaQ Dq p tau mu) + (v905 B thetaQ Dq p tau mu)
noncomputable def v907 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v46 p tau mu) * (v906 B thetaQ Dq p tau mu)
noncomputable def v908 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v909 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v908 B thetaQ Dq p tau mu)
noncomputable def v910 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v909 B thetaQ Dq p tau mu) / (v861 B thetaQ Dq p tau mu)
noncomputable def v911 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v907 B thetaQ Dq p tau mu) * (v910 B thetaQ Dq p tau mu)
noncomputable def v912 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v913 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v912 B thetaQ Dq p tau mu)
noncomputable def v914 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(EndpointNormalizedModel541.v46 p tau mu)
noncomputable def v915 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v913 B thetaQ Dq p tau mu) + (v914 B thetaQ Dq p tau mu)
noncomputable def v916 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v917 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v916 B thetaQ Dq p tau mu)
noncomputable def v918 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v917 B thetaQ Dq p tau mu) / (v861 B thetaQ Dq p tau mu)
noncomputable def v919 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v915 B thetaQ Dq p tau mu) * (v918 B thetaQ Dq p tau mu)
noncomputable def v920 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v911 B thetaQ Dq p tau mu) + (v919 B thetaQ Dq p tau mu)
noncomputable def v921 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v764 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v32 p tau mu)
noncomputable def v922 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v921 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v46 p tau mu)
noncomputable def v923 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v924 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v923 B thetaQ Dq p tau mu)
noncomputable def v925 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v924 B thetaQ Dq p tau mu) / (v860 B thetaQ Dq p tau mu)
noncomputable def v926 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v922 B thetaQ Dq p tau mu) * (v925 B thetaQ Dq p tau mu)
noncomputable def v927 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v926 B thetaQ Dq p tau mu)
noncomputable def v928 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v920 B thetaQ Dq p tau mu) + (v927 B thetaQ Dq p tau mu)
noncomputable def v929 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v764 B thetaQ Dq p tau mu) * (v901 B thetaQ Dq p tau mu)
noncomputable def v930 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v931 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v930 B thetaQ Dq p tau mu)
noncomputable def v932 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v929 B thetaQ Dq p tau mu)
noncomputable def v933 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v931 B thetaQ Dq p tau mu) + (v932 B thetaQ Dq p tau mu)
noncomputable def v934 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v935 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v934 B thetaQ Dq p tau mu)
noncomputable def v936 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v935 B thetaQ Dq p tau mu)
noncomputable def v937 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v936 B thetaQ Dq p tau mu)
noncomputable def v938 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v860 B thetaQ Dq p tau mu) ^ (v937 B thetaQ Dq p tau mu)
noncomputable def v939 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v940 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v939 B thetaQ Dq p tau mu)
noncomputable def v941 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v940 B thetaQ Dq p tau mu) / (v928 B thetaQ Dq p tau mu)
noncomputable def v942 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v938 B thetaQ Dq p tau mu) * (v941 B thetaQ Dq p tau mu)
noncomputable def v943 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v896 B thetaQ Dq p tau mu)
noncomputable def v944 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v890 B thetaQ Dq p tau mu) + (v943 B thetaQ Dq p tau mu)
noncomputable def v945 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v944 B thetaQ Dq p tau mu) ^ (2 : ℕ)
noncomputable def v946 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v942 B thetaQ Dq p tau mu) * (v945 B thetaQ Dq p tau mu)
noncomputable def v947 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v933 B thetaQ Dq p tau mu) ^ (2 : ℕ)
noncomputable def v948 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v949 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v948 B thetaQ Dq p tau mu)
noncomputable def v950 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v949 B thetaQ Dq p tau mu) / (v947 B thetaQ Dq p tau mu)
noncomputable def v951 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v946 B thetaQ Dq p tau mu) * (v950 B thetaQ Dq p tau mu)
noncomputable def v952 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v755 B thetaQ Dq p tau mu)
noncomputable def v953 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v952 B thetaQ Dq p tau mu) ^ (EndpointNormalizedModel541.v0 p tau mu)
noncomputable def v954 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v955 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v954 B thetaQ Dq p tau mu)
noncomputable def v956 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v953 B thetaQ Dq p tau mu)
noncomputable def v957 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v955 B thetaQ Dq p tau mu) + (v956 B thetaQ Dq p tau mu)
noncomputable def v958 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v959 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v958 B thetaQ Dq p tau mu)
noncomputable def v960 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v961 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v960 B thetaQ Dq p tau mu)
noncomputable def v962 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v961 B thetaQ Dq p tau mu) / (EndpointNormalizedModel541.v0 p tau mu)
noncomputable def v963 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v959 B thetaQ Dq p tau mu) * (v962 B thetaQ Dq p tau mu)
noncomputable def v964 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v957 B thetaQ Dq p tau mu) ^ (v963 B thetaQ Dq p tau mu)
noncomputable def v965 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v966 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v965 B thetaQ Dq p tau mu)
noncomputable def v967 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v964 B thetaQ Dq p tau mu)
noncomputable def v968 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v966 B thetaQ Dq p tau mu) + (v967 B thetaQ Dq p tau mu)
noncomputable def v969 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v842 B thetaQ Dq p tau mu) * (v968 B thetaQ Dq p tau mu)
noncomputable def v970 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v971 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v970 B thetaQ Dq p tau mu)
noncomputable def v972 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v971 B thetaQ Dq p tau mu) / (v953 B thetaQ Dq p tau mu)
noncomputable def v973 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v969 B thetaQ Dq p tau mu) * (v972 B thetaQ Dq p tau mu)
noncomputable def v974 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v975 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v974 B thetaQ Dq p tau mu)
noncomputable def v976 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v842 B thetaQ Dq p tau mu)
noncomputable def v977 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v975 B thetaQ Dq p tau mu) + (v976 B thetaQ Dq p tau mu)
noncomputable def v978 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v979 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v978 B thetaQ Dq p tau mu)
noncomputable def v980 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v979 B thetaQ Dq p tau mu) / (v953 B thetaQ Dq p tau mu)
noncomputable def v981 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v977 B thetaQ Dq p tau mu) * (v980 B thetaQ Dq p tau mu)
noncomputable def v982 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v973 B thetaQ Dq p tau mu) + (v981 B thetaQ Dq p tau mu)
noncomputable def v983 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) * (EndpointNormalizedModel541.v46 p tau mu)
noncomputable def v984 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v985 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v984 B thetaQ Dq p tau mu)
noncomputable def v986 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v985 B thetaQ Dq p tau mu) / (v952 B thetaQ Dq p tau mu)
noncomputable def v987 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v983 B thetaQ Dq p tau mu) * (v986 B thetaQ Dq p tau mu)
noncomputable def v988 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v987 B thetaQ Dq p tau mu) ^ (v768 B thetaQ Dq p tau mu)
noncomputable def v989 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v32 p tau mu) * (v964 B thetaQ Dq p tau mu)
noncomputable def v990 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v991 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v990 B thetaQ Dq p tau mu)
noncomputable def v992 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v991 B thetaQ Dq p tau mu) / (v952 B thetaQ Dq p tau mu)
noncomputable def v993 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v989 B thetaQ Dq p tau mu) * (v992 B thetaQ Dq p tau mu)
noncomputable def v994 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v964 B thetaQ Dq p tau mu) ^ (v768 B thetaQ Dq p tau mu)
noncomputable def v995 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v996 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v995 B thetaQ Dq p tau mu)
noncomputable def v997 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v994 B thetaQ Dq p tau mu)
noncomputable def v998 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v996 B thetaQ Dq p tau mu) + (v997 B thetaQ Dq p tau mu)
noncomputable def v999 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v46 p tau mu) * (v998 B thetaQ Dq p tau mu)
noncomputable def v1000 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v1001 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1000 B thetaQ Dq p tau mu)
noncomputable def v1002 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1001 B thetaQ Dq p tau mu) / (v953 B thetaQ Dq p tau mu)
noncomputable def v1003 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v999 B thetaQ Dq p tau mu) * (v1002 B thetaQ Dq p tau mu)
noncomputable def v1004 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v1005 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1004 B thetaQ Dq p tau mu)
noncomputable def v1006 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(EndpointNormalizedModel541.v46 p tau mu)
noncomputable def v1007 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1005 B thetaQ Dq p tau mu) + (v1006 B thetaQ Dq p tau mu)
noncomputable def v1008 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v1009 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1008 B thetaQ Dq p tau mu)
noncomputable def v1010 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1009 B thetaQ Dq p tau mu) / (v953 B thetaQ Dq p tau mu)
noncomputable def v1011 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1007 B thetaQ Dq p tau mu) * (v1010 B thetaQ Dq p tau mu)
noncomputable def v1012 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1003 B thetaQ Dq p tau mu) + (v1011 B thetaQ Dq p tau mu)
noncomputable def v1013 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v764 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v32 p tau mu)
noncomputable def v1014 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1013 B thetaQ Dq p tau mu) * (EndpointNormalizedModel541.v46 p tau mu)
noncomputable def v1015 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v1016 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1015 B thetaQ Dq p tau mu)
noncomputable def v1017 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1016 B thetaQ Dq p tau mu) / (v952 B thetaQ Dq p tau mu)
noncomputable def v1018 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1014 B thetaQ Dq p tau mu) * (v1017 B thetaQ Dq p tau mu)
noncomputable def v1019 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v1018 B thetaQ Dq p tau mu)
noncomputable def v1020 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1012 B thetaQ Dq p tau mu) + (v1019 B thetaQ Dq p tau mu)
noncomputable def v1021 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v764 B thetaQ Dq p tau mu) * (v993 B thetaQ Dq p tau mu)
noncomputable def v1022 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v1023 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1022 B thetaQ Dq p tau mu)
noncomputable def v1024 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v1021 B thetaQ Dq p tau mu)
noncomputable def v1025 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1023 B thetaQ Dq p tau mu) + (v1024 B thetaQ Dq p tau mu)
noncomputable def v1026 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v1027 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1026 B thetaQ Dq p tau mu)
noncomputable def v1028 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v1027 B thetaQ Dq p tau mu)
noncomputable def v1029 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (EndpointNormalizedModel541.v0 p tau mu) + (v1028 B thetaQ Dq p tau mu)
noncomputable def v1030 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v952 B thetaQ Dq p tau mu) ^ (v1029 B thetaQ Dq p tau mu)
noncomputable def v1031 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v1032 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1031 B thetaQ Dq p tau mu)
noncomputable def v1033 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1032 B thetaQ Dq p tau mu) / (v1020 B thetaQ Dq p tau mu)
noncomputable def v1034 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1030 B thetaQ Dq p tau mu) * (v1033 B thetaQ Dq p tau mu)
noncomputable def v1035 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := -(v988 B thetaQ Dq p tau mu)
noncomputable def v1036 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v982 B thetaQ Dq p tau mu) + (v1035 B thetaQ Dq p tau mu)
noncomputable def v1037 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1036 B thetaQ Dq p tau mu) ^ (2 : ℕ)
noncomputable def v1038 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1034 B thetaQ Dq p tau mu) * (v1037 B thetaQ Dq p tau mu)
noncomputable def v1039 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1025 B thetaQ Dq p tau mu) ^ (2 : ℕ)
noncomputable def v1040 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v1041 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1040 B thetaQ Dq p tau mu)
noncomputable def v1042 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1041 B thetaQ Dq p tau mu) / (v1039 B thetaQ Dq p tau mu)
noncomputable def v1043 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1038 B thetaQ Dq p tau mu) * (v1042 B thetaQ Dq p tau mu)
noncomputable def v1044 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := max (v951 B thetaQ Dq p tau mu) (v1043 B thetaQ Dq p tau mu)
noncomputable def v1045 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (Dq : ℝ)
noncomputable def v1046 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v1047 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1046 B thetaQ Dq p tau mu) / (DirectCoefficientTemplate.v749 (prefixBounds B) thetaQ p tau mu)
noncomputable def v1048 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨1, by decide⟩).hi : ℝ)
noncomputable def v1049 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1048 B thetaQ Dq p tau mu) ^ (2 : ℕ)
noncomputable def v1050 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v1051 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (DirectCoefficientTemplate.v752 (prefixBounds B) thetaQ p tau mu) * (v1050 B thetaQ Dq p tau mu)
noncomputable def v1052 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1049 B thetaQ Dq p tau mu) / (v1051 B thetaQ Dq p tau mu)
noncomputable def v1053 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1047 B thetaQ Dq p tau mu) + (v1052 B thetaQ Dq p tau mu)
noncomputable def v1054 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1045 B thetaQ Dq p tau mu) - (v1053 B thetaQ Dq p tau mu)
noncomputable def v1055 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v1056 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (DirectCoefficientTemplate.v752 (prefixBounds B) thetaQ p tau mu) * (v1055 B thetaQ Dq p tau mu)
noncomputable def v1057 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨74, by decide⟩).hi : ℝ)
noncomputable def v1058 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1057 B thetaQ Dq p tau mu) ^ (2 : ℕ)
noncomputable def v1059 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1058 B thetaQ Dq p tau mu) / (v1045 B thetaQ Dq p tau mu)
noncomputable def v1060 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1056 B thetaQ Dq p tau mu) - (v1059 B thetaQ Dq p tau mu)
noncomputable def v1061 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v1062 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1045 B thetaQ Dq p tau mu) * (v1061 B thetaQ Dq p tau mu)
noncomputable def v1063 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v1064 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1063 B thetaQ Dq p tau mu) / (v1062 B thetaQ Dq p tau mu)
noncomputable def v1065 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((3 / 2) : ℚ) : ℝ)
noncomputable def v1066 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1065 B thetaQ Dq p tau mu) / (DirectCoefficientTemplate.v753 (prefixBounds B) thetaQ p tau mu)
noncomputable def v1067 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((2 / 1) : ℚ) : ℝ)
noncomputable def v1068 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1067 B thetaQ Dq p tau mu) / (v1060 B thetaQ Dq p tau mu)
noncomputable def v1069 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1066 B thetaQ Dq p tau mu) + (v1068 B thetaQ Dq p tau mu)
noncomputable def v1070 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((1 / 1) : ℚ) : ℝ)
noncomputable def v1071 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1070 B thetaQ Dq p tau mu) / (v1069 B thetaQ Dq p tau mu)
noncomputable def v1072 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := min (v1064 B thetaQ Dq p tau mu) (v1071 B thetaQ Dq p tau mu)
noncomputable def v1073 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (((4 / 1) : ℚ) : ℝ)
noncomputable def v1074 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (ProjectedCoefficientTemplate.v103 (DirectCoefficientTemplate.prefixBounds (prefixBounds B)) thetaQ p tau mu) * (v1073 B thetaQ Dq p tau mu)
noncomputable def v1075 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨68, by decide⟩).lo : ℝ)
noncomputable def v1076 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1074 B thetaQ Dq p tau mu) * (v1075 B thetaQ Dq p tau mu)
noncomputable def v1077 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1076 B thetaQ Dq p tau mu) * (v1072 B thetaQ Dq p tau mu)
noncomputable def v1078 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨841, by decide⟩).hi : ℝ)
noncomputable def v1079 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1077 B thetaQ Dq p tau mu) - (v1078 B thetaQ Dq p tau mu)
noncomputable def v1080 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨1044, by decide⟩).hi : ℝ)
noncomputable def v1081 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := (v1077 B thetaQ Dq p tau mu) - (v1080 B thetaQ Dq p tau mu)
noncomputable def v1082 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : ℝ := ((B ⟨32, by decide⟩).hi : ℝ)
noncomputable def values (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) : List ℝ := (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu), (v826 B thetaQ Dq p tau mu), (v827 B thetaQ Dq p tau mu), (v828 B thetaQ Dq p tau mu), (v829 B thetaQ Dq p tau mu), (v830 B thetaQ Dq p tau mu), (v831 B thetaQ Dq p tau mu), (v832 B thetaQ Dq p tau mu), (v833 B thetaQ Dq p tau mu), (v834 B thetaQ Dq p tau mu), (v835 B thetaQ Dq p tau mu), (v836 B thetaQ Dq p tau mu), (v837 B thetaQ Dq p tau mu), (v838 B thetaQ Dq p tau mu), (v839 B thetaQ Dq p tau mu), (v840 B thetaQ Dq p tau mu), (v841 B thetaQ Dq p tau mu), (v842 B thetaQ Dq p tau mu), (v843 B thetaQ Dq p tau mu), (v844 B thetaQ Dq p tau mu), (v845 B thetaQ Dq p tau mu), (v846 B thetaQ Dq p tau mu), (v847 B thetaQ Dq p tau mu), (v848 B thetaQ Dq p tau mu), (v849 B thetaQ Dq p tau mu), (v850 B thetaQ Dq p tau mu), (v851 B thetaQ Dq p tau mu), (v852 B thetaQ Dq p tau mu), (v853 B thetaQ Dq p tau mu), (v854 B thetaQ Dq p tau mu), (v855 B thetaQ Dq p tau mu), (v856 B thetaQ Dq p tau mu), (v857 B thetaQ Dq p tau mu), (v858 B thetaQ Dq p tau mu), (v859 B thetaQ Dq p tau mu), (v860 B thetaQ Dq p tau mu), (v861 B thetaQ Dq p tau mu), (v862 B thetaQ Dq p tau mu), (v863 B thetaQ Dq p tau mu), (v864 B thetaQ Dq p tau mu), (v865 B thetaQ Dq p tau mu), (v866 B thetaQ Dq p tau mu), (v867 B thetaQ Dq p tau mu), (v868 B thetaQ Dq p tau mu), (v869 B thetaQ Dq p tau mu), (v870 B thetaQ Dq p tau mu), (v871 B thetaQ Dq p tau mu), (v872 B thetaQ Dq p tau mu), (v873 B thetaQ Dq p tau mu), (v874 B thetaQ Dq p tau mu), (v875 B thetaQ Dq p tau mu), (v876 B thetaQ Dq p tau mu), (v877 B thetaQ Dq p tau mu), (v878 B thetaQ Dq p tau mu), (v879 B thetaQ Dq p tau mu), (v880 B thetaQ Dq p tau mu), (v881 B thetaQ Dq p tau mu), (v882 B thetaQ Dq p tau mu), (v883 B thetaQ Dq p tau mu), (v884 B thetaQ Dq p tau mu), (v885 B thetaQ Dq p tau mu), (v886 B thetaQ Dq p tau mu), (v887 B thetaQ Dq p tau mu), (v888 B thetaQ Dq p tau mu), (v889 B thetaQ Dq p tau mu), (v890 B thetaQ Dq p tau mu), (v891 B thetaQ Dq p tau mu), (v892 B thetaQ Dq p tau mu), (v893 B thetaQ Dq p tau mu), (v894 B thetaQ Dq p tau mu), (v895 B thetaQ Dq p tau mu), (v896 B thetaQ Dq p tau mu), (v897 B thetaQ Dq p tau mu), (v898 B thetaQ Dq p tau mu), (v899 B thetaQ Dq p tau mu), (v900 B thetaQ Dq p tau mu), (v901 B thetaQ Dq p tau mu), (v902 B thetaQ Dq p tau mu), (v903 B thetaQ Dq p tau mu), (v904 B thetaQ Dq p tau mu), (v905 B thetaQ Dq p tau mu), (v906 B thetaQ Dq p tau mu), (v907 B thetaQ Dq p tau mu), (v908 B thetaQ Dq p tau mu), (v909 B thetaQ Dq p tau mu), (v910 B thetaQ Dq p tau mu), (v911 B thetaQ Dq p tau mu), (v912 B thetaQ Dq p tau mu), (v913 B thetaQ Dq p tau mu), (v914 B thetaQ Dq p tau mu), (v915 B thetaQ Dq p tau mu), (v916 B thetaQ Dq p tau mu), (v917 B thetaQ Dq p tau mu), (v918 B thetaQ Dq p tau mu), (v919 B thetaQ Dq p tau mu), (v920 B thetaQ Dq p tau mu), (v921 B thetaQ Dq p tau mu), (v922 B thetaQ Dq p tau mu), (v923 B thetaQ Dq p tau mu), (v924 B thetaQ Dq p tau mu), (v925 B thetaQ Dq p tau mu), (v926 B thetaQ Dq p tau mu), (v927 B thetaQ Dq p tau mu), (v928 B thetaQ Dq p tau mu), (v929 B thetaQ Dq p tau mu), (v930 B thetaQ Dq p tau mu), (v931 B thetaQ Dq p tau mu), (v932 B thetaQ Dq p tau mu), (v933 B thetaQ Dq p tau mu), (v934 B thetaQ Dq p tau mu), (v935 B thetaQ Dq p tau mu), (v936 B thetaQ Dq p tau mu), (v937 B thetaQ Dq p tau mu), (v938 B thetaQ Dq p tau mu), (v939 B thetaQ Dq p tau mu), (v940 B thetaQ Dq p tau mu), (v941 B thetaQ Dq p tau mu), (v942 B thetaQ Dq p tau mu), (v943 B thetaQ Dq p tau mu), (v944 B thetaQ Dq p tau mu), (v945 B thetaQ Dq p tau mu), (v946 B thetaQ Dq p tau mu), (v947 B thetaQ Dq p tau mu), (v948 B thetaQ Dq p tau mu), (v949 B thetaQ Dq p tau mu), (v950 B thetaQ Dq p tau mu), (v951 B thetaQ Dq p tau mu), (v952 B thetaQ Dq p tau mu), (v953 B thetaQ Dq p tau mu), (v954 B thetaQ Dq p tau mu), (v955 B thetaQ Dq p tau mu), (v956 B thetaQ Dq p tau mu), (v957 B thetaQ Dq p tau mu), (v958 B thetaQ Dq p tau mu), (v959 B thetaQ Dq p tau mu), (v960 B thetaQ Dq p tau mu), (v961 B thetaQ Dq p tau mu), (v962 B thetaQ Dq p tau mu), (v963 B thetaQ Dq p tau mu), (v964 B thetaQ Dq p tau mu), (v965 B thetaQ Dq p tau mu), (v966 B thetaQ Dq p tau mu), (v967 B thetaQ Dq p tau mu), (v968 B thetaQ Dq p tau mu), (v969 B thetaQ Dq p tau mu), (v970 B thetaQ Dq p tau mu), (v971 B thetaQ Dq p tau mu), (v972 B thetaQ Dq p tau mu), (v973 B thetaQ Dq p tau mu), (v974 B thetaQ Dq p tau mu), (v975 B thetaQ Dq p tau mu), (v976 B thetaQ Dq p tau mu), (v977 B thetaQ Dq p tau mu), (v978 B thetaQ Dq p tau mu), (v979 B thetaQ Dq p tau mu), (v980 B thetaQ Dq p tau mu), (v981 B thetaQ Dq p tau mu), (v982 B thetaQ Dq p tau mu), (v983 B thetaQ Dq p tau mu), (v984 B thetaQ Dq p tau mu), (v985 B thetaQ Dq p tau mu), (v986 B thetaQ Dq p tau mu), (v987 B thetaQ Dq p tau mu), (v988 B thetaQ Dq p tau mu), (v989 B thetaQ Dq p tau mu), (v990 B thetaQ Dq p tau mu), (v991 B thetaQ Dq p tau mu), (v992 B thetaQ Dq p tau mu), (v993 B thetaQ Dq p tau mu), (v994 B thetaQ Dq p tau mu), (v995 B thetaQ Dq p tau mu), (v996 B thetaQ Dq p tau mu), (v997 B thetaQ Dq p tau mu), (v998 B thetaQ Dq p tau mu), (v999 B thetaQ Dq p tau mu), (v1000 B thetaQ Dq p tau mu), (v1001 B thetaQ Dq p tau mu), (v1002 B thetaQ Dq p tau mu), (v1003 B thetaQ Dq p tau mu), (v1004 B thetaQ Dq p tau mu), (v1005 B thetaQ Dq p tau mu), (v1006 B thetaQ Dq p tau mu), (v1007 B thetaQ Dq p tau mu), (v1008 B thetaQ Dq p tau mu), (v1009 B thetaQ Dq p tau mu), (v1010 B thetaQ Dq p tau mu), (v1011 B thetaQ Dq p tau mu), (v1012 B thetaQ Dq p tau mu), (v1013 B thetaQ Dq p tau mu), (v1014 B thetaQ Dq p tau mu), (v1015 B thetaQ Dq p tau mu), (v1016 B thetaQ Dq p tau mu), (v1017 B thetaQ Dq p tau mu), (v1018 B thetaQ Dq p tau mu), (v1019 B thetaQ Dq p tau mu), (v1020 B thetaQ Dq p tau mu), (v1021 B thetaQ Dq p tau mu), (v1022 B thetaQ Dq p tau mu), (v1023 B thetaQ Dq p tau mu), (v1024 B thetaQ Dq p tau mu), (v1025 B thetaQ Dq p tau mu), (v1026 B thetaQ Dq p tau mu), (v1027 B thetaQ Dq p tau mu), (v1028 B thetaQ Dq p tau mu), (v1029 B thetaQ Dq p tau mu), (v1030 B thetaQ Dq p tau mu), (v1031 B thetaQ Dq p tau mu), (v1032 B thetaQ Dq p tau mu), (v1033 B thetaQ Dq p tau mu), (v1034 B thetaQ Dq p tau mu), (v1035 B thetaQ Dq p tau mu), (v1036 B thetaQ Dq p tau mu), (v1037 B thetaQ Dq p tau mu), (v1038 B thetaQ Dq p tau mu), (v1039 B thetaQ Dq p tau mu), (v1040 B thetaQ Dq p tau mu), (v1041 B thetaQ Dq p tau mu), (v1042 B thetaQ Dq p tau mu), (v1043 B thetaQ Dq p tau mu), (v1044 B thetaQ Dq p tau mu), (v1045 B thetaQ Dq p tau mu), (v1046 B thetaQ Dq p tau mu), (v1047 B thetaQ Dq p tau mu), (v1048 B thetaQ Dq p tau mu), (v1049 B thetaQ Dq p tau mu), (v1050 B thetaQ Dq p tau mu), (v1051 B thetaQ Dq p tau mu), (v1052 B thetaQ Dq p tau mu), (v1053 B thetaQ Dq p tau mu), (v1054 B thetaQ Dq p tau mu), (v1055 B thetaQ Dq p tau mu), (v1056 B thetaQ Dq p tau mu), (v1057 B thetaQ Dq p tau mu), (v1058 B thetaQ Dq p tau mu), (v1059 B thetaQ Dq p tau mu), (v1060 B thetaQ Dq p tau mu), (v1061 B thetaQ Dq p tau mu), (v1062 B thetaQ Dq p tau mu), (v1063 B thetaQ Dq p tau mu), (v1064 B thetaQ Dq p tau mu), (v1065 B thetaQ Dq p tau mu), (v1066 B thetaQ Dq p tau mu), (v1067 B thetaQ Dq p tau mu), (v1068 B thetaQ Dq p tau mu), (v1069 B thetaQ Dq p tau mu), (v1070 B thetaQ Dq p tau mu), (v1071 B thetaQ Dq p tau mu), (v1072 B thetaQ Dq p tau mu), (v1073 B thetaQ Dq p tau mu), (v1074 B thetaQ Dq p tau mu), (v1075 B thetaQ Dq p tau mu), (v1076 B thetaQ Dq p tau mu), (v1077 B thetaQ Dq p tau mu), (v1078 B thetaQ Dq p tau mu), (v1079 B thetaQ Dq p tau mu), (v1080 B thetaQ Dq p tau mu), (v1081 B thetaQ Dq p tau mu), (v1082 B thetaQ Dq p tau mu)])
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix_754 (B : Fin 1083 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 754) =
      some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ []) := by
  simpa only [show (skeleton B thetaQ Dq).take 754 = DirectCoefficientTemplate.skeleton (prefixBounds B) thetaQ from rfl, List.append_nil] using
    DirectCoefficientTemplate.eval_skeleton (prefixBounds B) thetaQ p tau mu
end HlawkaSchatten.AboveExponent.Checks.DirectEndpointUpperTemplate

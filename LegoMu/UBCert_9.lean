module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_9 : checkGFRangeFast 648 720 = true := by decide +kernel
lemma gp_shard_9 : checkGPRangeFast 612 680 = true := by decide +kernel

end LegoMu.UBCert

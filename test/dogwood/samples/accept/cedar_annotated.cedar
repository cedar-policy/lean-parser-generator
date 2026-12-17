@id("a") permit(principal == User::"alice", action in [Action::"read"], resource) when { resource.owner == principal } unless { context.flag };

permit(principal, action, resource)
when { principal.active };
unless { principal.suspended };

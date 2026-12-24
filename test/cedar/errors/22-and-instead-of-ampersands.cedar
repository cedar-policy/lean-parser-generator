permit(principal, action, resource)
when { principal.role == "admin" and resource.public };
